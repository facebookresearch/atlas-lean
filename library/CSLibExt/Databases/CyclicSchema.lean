/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.AcyclicSchema

/-!
# No full reducer for a cycle of binary schemes

For $n \ge 3$, the cycle schema has $n$ attributes $0, \dots, n-1$ and $n$ binary relation
schemes $\{i, i+1\}$, indices modulo $n$. It has no full semijoin reducer. The witness is a
pairwise consistent instance with nonempty relations and an empty full join: every scheme
$\{i, i+1\}$ with $i + 1 < n$ forces its two attributes to be equal, and the closing scheme
$\{n-1, 0\}$ forces them to differ. Only the values $0$ and $1$ occur.

For $n = 2$ the two schemes are both $\{0, 1\}$, so the instance is not pairwise consistent,
and a full reducer exists: semijoining each relation with the other replaces both by their
intersection (both facts are checked in the tests). The hypothesis $3 \le n$ excludes this case.

Exercise 6.26(c) of the reference below asks to show that this schema has no full reducer
without the book's Theorem 6.4.5, and the proof here does not use it. This uniform family of
counterexamples is derived here; the encoding of the cycle is our own.

## References

* [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
  (Example 6.4.1 and Exercise 6.26)][abiteboul1995foundations].
-/

@[expose] public section

namespace Cslib.Databases
namespace AcyclicSchema

variable {n : ℕ} [NeZero n]

/-- **Cycle schema.** For $n \ge 1$, the cycle schema on the attributes $0, \dots, n-1$ has the
relation names $0, \dots, n-1$, and relation $i$ has the scheme $\{i, i+1\}$, with $i + 1$
computed modulo $n$.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Example 6.4.1, pp. 126–127)][abiteboul1995foundations], with the attributes $A_1, \dots, A_n$
numbered from $0$ here. -/
def cycleSchema (n : ℕ) [NeZero n] (i : Fin n) : Finset (Fin n) := {i, i + 1}

/-- **Rows of the cycle witness.** Let $n \ge 1$, let $i \in \{0, \dots, n-1\}$ and let $v$ be a
natural number. The row $r_i(v)$ is the tuple of natural numbers defined exactly on
$\{i, i+1\}$, with $i + 1$ computed modulo $n$, that maps $i$ to $v$ and, when $i + 1 \ne i$, maps
$i + 1$ to $v$ if $i < n - 1$ and to $\max(1 - v, 0)$ if $i = n - 1$.

Source: defined here. -/
def cycleRow (i : Fin n) (v : ℕ) : Tuple (Fin n) ℕ := fun a =>
  if a = i then some v else if a = i + 1 then some (if i.val + 1 = n then 1 - v else v) else none

/-- **Cycle witness.** For $n \ge 1$, the cycle witness gives each relation $i$ of the cycle
schema the two rows $r_i(0)$ and $r_i(1)$. Here $r_i(v)$ is defined exactly on $\{i, i+1\}$, with
$i + 1$ computed modulo $n$, maps $i$ to $v$ and maps $i + 1$ to $v$, except that for $n \ge 2$
the row $r_{n-1}(v)$ maps $0$ to $1 - v$.

Source: defined here. -/
def cycleRelations (n : ℕ) [NeZero n] (i : Fin n) : Finset (Tuple (Fin n) ℕ) :=
  ({0, 1} : Finset ℕ).image (cycleRow i)

private theorem eq_add_one_iff' (a i : Fin n) :
    a = i + 1 ↔ (a.val = i.val + 1 ∨ (i.val + 1 = n ∧ a.val = 0)) := by
  have hi := i.isLt
  have ha := a.isLt
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one']
  rcases Nat.lt_or_ge (i.val + 1) n with h | h
  · rw [Nat.add_mod_mod, Nat.mod_eq_of_lt h]
    omega
  · have h' : i.val + 1 = n := by omega
    rw [Nat.add_mod_mod, h', Nat.mod_self]
    omega

private theorem ne_add_one (hn : 2 ≤ n) (i : Fin n) : i ≠ i + 1 := by
  rw [Ne, eq_add_one_iff']
  have := i.isLt
  omega

/-- **Membership in the cycle witness.** Let $n \ge 1$. In the cycle witness on the attributes
$0, \dots, n-1$, a tuple belongs to relation $i$ if and only if it is the row $r_i(v)$ for some
natural number $v \le 1$, where $r_i(v)$ is defined exactly on $\{i, i+1\}$, with $i + 1$ computed
modulo $n$, maps $i$ to $v$ and maps $i + 1$ to $v$, except that for $n \ge 2$ the row
$r_{n-1}(v)$ maps $0$ to $1 - v$.

Source: derived here. -/
theorem mem_cycleRelations {i : Fin n} {t : Tuple (Fin n) ℕ} :
    t ∈ cycleRelations n i ↔ ∃ v ≤ 1, cycleRow i v = t := by
  simp only [cycleRelations, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, by omega, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, by omega, rfl⟩

/-- **The cycle witness conforms.** Let $n \ge 1$ and let $S_i = \{i, i+1\}$, with $i + 1$
computed modulo $n$, be the schemes of the cycle schema on the attributes $0, \dots, n-1$. In the
cycle witness, which gives relation $i$ the two rows $r_i(0)$ and $r_i(1)$ (each maps $i$ to its
value $v$ and $i + 1$ to $v$, except that for $n \ge 2$ the row $r_{n-1}(v)$ maps $0$ to $1 - v$),
every row of relation $i$ is defined exactly on $S_i$.

Source: derived here. -/
theorem conforms_cycle : Expr.Conforms (cycleSchema n) (cycleRelations n) := by
  intro i t ht a
  obtain ⟨v, -, rfl⟩ := mem_cycleRelations.mp ht
  simp only [cycleRow]
  split_ifs <;> simp [cycleSchema, *]

/-- **Every row of the cycle witness has a partner.** Let $n \ge 3$ and consider the cycle
witness on the attributes $0, \dots, n-1$: relation $i$ has the scheme $\{i, i+1\}$, with $i + 1$
computed modulo $n$, and holds the rows $r_i(0)$ and $r_i(1)$, where $r_i(v)$ maps $i$ to $v$ and
$i + 1$ to $v$, except that $r_{n-1}(v)$ maps $0$ to $1 - v$. For all $i, j$ and every natural
number $v \le 1$, there is a natural number $w \le 1$ such that $r_i(v)$ and $r_j(w)$ agree on
every attribute where both are defined.

Source: derived here. -/
theorem exists_compatible_cycleRow (hn : 3 ≤ n) (i j : Fin n) {v : ℕ} (hv : v ≤ 1) :
    ∃ w ≤ 1, (cycleRow i v).Compatible (cycleRow j w) := by
  have hi := i.isLt
  have hj := j.isLt
  refine ⟨if i.val = j.val + 1 ∨ (j.val + 1 = n ∧ i.val = 0) then
      (if j.val + 1 = n then 1 - v else v)
    else if j.val = i.val + 1 ∨ (i.val + 1 = n ∧ j.val = 0) then
      (if i.val + 1 = n then 1 - v else v)
    else v, by split_ifs <;> omega, fun a => ?_⟩
  have ha := a.isLt
  simp only [cycleRow, eq_add_one_iff']
  simp only [Fin.ext_iff]
  split_ifs <;> simp <;> omega

/-- **The cycle witness is pairwise consistent.** Let $n \ge 3$ and let $S_i = \{i, i+1\}$, with
$i + 1$ computed modulo $n$, be the schemes of the cycle schema on the attributes $0, \dots, n-1$.
Let $I_i = \{r_i(0), r_i(1)\}$, where $r_i(v)$ is the tuple of natural numbers defined exactly on
$S_i$ that maps $i$ to $v$ and $i + 1$ to $v$, except that $r_{n-1}(v)$ maps $0$ to $1 - v$. Then
$\pi_{S_i}(I_i \bowtie I_j) = I_i$ for all $i$ and $j$, where $\bowtie$ is the natural join and
$\pi_{S_i}$ is projection onto $S_i$.

Source: derived here. -/
theorem pairwiseConsistent_cycle (hn : 3 ≤ n) :
    PairwiseConsistent (cycleSchema n) (cycleRelations n) := by
  intro i j
  ext t
  rw [mem_project_join_iff (conforms_cycle i)]
  refine ⟨And.left, fun ht => ⟨ht, ?_⟩⟩
  obtain ⟨v, hv, rfl⟩ := mem_cycleRelations.mp ht
  obtain ⟨w, hw, hc⟩ := exists_compatible_cycleRow hn i j hv
  exact ⟨cycleRow j w, mem_cycleRelations.mpr ⟨w, hw, rfl⟩, hc⟩

/-- **The cycle witness has an empty full join.** Let $n \ge 2$ and let $S_i = \{i, i+1\}$, with
$i + 1$ computed modulo $n$, be the schemes of the cycle schema on the attributes $0, \dots, n-1$.
Let $I_i = \{r_i(0), r_i(1)\}$, where $r_i(v)$ is the tuple of natural numbers defined exactly on
$S_i$ that maps $i$ to $v$ and $i + 1$ to $v$, except that $r_{n-1}(v)$ maps $0$ to $1 - v$. Then
no tuple defined exactly on $\{0, \dots, n-1\}$ has its restriction to every $S_j$ in $I_j$: the
full natural join of the $I_j$ is empty.

Source: derived here. -/
theorem fullJoin_cycle (hn : 2 ≤ n) : fullJoin (cycleSchema n) (cycleRelations n) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro t ⟨-, h⟩
  have edge : ∀ i : Fin n, ∃ v ≤ 1, t i = some v ∧
      t (i + 1) = some (if i.val + 1 = n then 1 - v else v) := by
    intro i
    obtain ⟨v, hv, hrow⟩ := mem_cycleRelations.mp (h i)
    refine ⟨v, hv, ?_, ?_⟩
    · have := congrFun hrow i
      simp only [cycleRow, cycleSchema, Tuple.restrict_apply, Finset.mem_insert,
        Finset.mem_singleton, true_or, ↓reduceIte] at this
      exact this.symm
    · have := congrFun hrow (i + 1)
      simp only [cycleRow, cycleSchema, (ne_add_one hn i).symm, Tuple.restrict_apply,
        Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte] at this
      exact this.symm
  have all : ∀ k (hk : k < n), t ⟨k, hk⟩ = t 0 := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have hs : (⟨k + 1, hk⟩ : Fin n) = ⟨k, by omega⟩ + 1 := by
        rw [eq_add_one_iff']
        exact Or.inl rfl
      obtain ⟨v, -, h1, h2⟩ := edge ⟨k, by omega⟩
      have hc : ¬ ((⟨k, by omega⟩ : Fin n).val + 1 = n) := by change ¬ (k + 1 = n); omega
      simp only [hc, ↓reduceIte] at h2
      rw [hs, h2, ← h1, ih]
  have hlast : (0 : Fin n) = ⟨n - 1, by omega⟩ + 1 := by
    rw [eq_add_one_iff']
    simp
    omega
  obtain ⟨v, hv, h1, h2⟩ := edge ⟨n - 1, by omega⟩
  have hc : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by change n - 1 + 1 = n; omega
  simp only [hc, ↓reduceIte] at h2
  rw [← hlast, ← all (n - 1) (by omega), h1] at h2
  simp only [Option.some.injEq] at h2
  omega

/-- **The cycle witness is not globally consistent.** Let $n \ge 2$ and let $S_i = \{i, i+1\}$,
with $i + 1$ computed modulo $n$, be the schemes of the cycle schema on the attributes
$0, \dots, n-1$. Let $I_i = \{r_i(0), r_i(1)\}$, where $r_i(v)$ is the tuple of natural numbers
defined exactly on $S_i$ that maps $i$ to $v$ and $i + 1$ to $v$, except that $r_{n-1}(v)$ maps $0$
to $1 - v$. This instance is not globally consistent: for some $i$, $I_i$ is not the set of
restrictions to $S_i$ of the tuples of the full natural join, the tuples defined exactly on
$\{0, \dots, n-1\}$ whose restriction to every $S_j$ lies in $I_j$.

Source: derived here. -/
theorem not_globallyConsistent_cycle (hn : 2 ≤ n) :
    ¬ GloballyConsistent (cycleSchema n) (cycleRelations n) := by
  intro h
  have ht : cycleRow (0 : Fin n) 0 ∈ (cycleRelations n 0 : Set (Tuple (Fin n) ℕ)) :=
    Finset.mem_coe.mpr (mem_cycleRelations.mpr ⟨0, Nat.zero_le 1, rfl⟩)
  rw [← h 0, fullJoin_cycle hn, Set.image_empty] at ht
  exact ht

/-- **Pairwise consistency does not imply global consistency on a cycle.** Let $n \ge 3$ and let
$S_i = \{i, i+1\}$, with $i + 1$ computed modulo $n$, be the schemes of the cycle schema on the
attributes $0, \dots, n-1$. Some instance $I$, giving each relation $i$ a finite set $I_i$ of
tuples of natural numbers defined exactly on $S_i$, is pairwise consistent,
$\pi_{S_i}(I_i \bowtie I_j) = I_i$ for all $i$ and $j$, but not globally consistent: for some $i$,
$I_i$ is not the set of restrictions to $S_i$ of the tuples of the full natural join, the tuples
defined exactly on $\{0, \dots, n-1\}$ whose restriction to every $S_j$ lies in $I_j$.

Source: derived here. -/
theorem exists_pairwiseConsistent_not_globallyConsistent_cycle (hn : 3 ≤ n) :
    ∃ I, Expr.Conforms (cycleSchema n) I ∧ PairwiseConsistent (cycleSchema n) I ∧
      ¬ GloballyConsistent (cycleSchema n) I :=
  ⟨cycleRelations n, conforms_cycle, pairwiseConsistent_cycle hn,
    not_globallyConsistent_cycle (by omega)⟩

/-- **No full reducer for a cycle.** Let $n \ge 3$ and let $S_i = \{i, i+1\}$, with $i + 1$
computed modulo $n$, be the schemes of the cycle schema on the attributes $0, \dots, n-1$. An
instance gives each relation $i$ a finite set $I_i$ of tuples of natural numbers defined exactly
on $S_i$; it is globally consistent when every $I_i$ is the set of restrictions to $S_i$ of the
tuples of its full natural join. The cycle schema has no full semijoin reducer: no finite list
of commands $I_i := \pi_{S_i}(I_i \bowtie I_j)$, run in order, makes every instance globally
consistent.

Source: derived here, for [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*,
Addison-Wesley, 1995 (Exercise 6.26(c), p. 140)][abiteboul1995foundations]. -/
theorem not_hasFullReducer_cycleSchema (hn : 3 ≤ n) : ¬ HasFullReducer (cycleSchema n) :=
  fun h => not_globallyConsistent_cycle (by omega)
    (globallyConsistent_of_hasFullReducer h conforms_cycle (pairwiseConsistent_cycle hn))

end AcyclicSchema
end Cslib.Databases

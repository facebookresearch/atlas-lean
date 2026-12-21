/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.InducedWidth
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

/-!
# Bucket elimination over a commutative semiring

Let `R` be a commutative semiring and `V` a finite type of variables, the variable `v` taking
values in a finite domain `D v`. A factor has a scope, a finite set of variables, and a value in
`R` at each assignment `x : ∀ v, D v`; it is well scoped when that value depends only on the
variables of its scope (`Factor.WellScoped`). The full marginal of a list `F` of factors is the sum
over all assignments of the product of the values of the factors (`fullMarginal`).

Bucket elimination along an ordering `order : V ≃ Fin n` eliminates the variables from the highest
rank to the lowest. Eliminating `v` replaces the pending factors whose scope contains `v`, the
bucket of `v`, by their message: the factor on the union of their scopes without `v` whose value at
`x` is the sum over the values `a` of `v` of the product of the bucket's values at `x` with `v` set
to `a` (`message`, `eliminate`). The factors left at the end have empty scopes; their product is
the result (`bucketElim`). The interaction graph is the primal graph of the scopes
(`primalGraph`), and `w*` below is `SimpleGraph.inducedWidth order (primalGraph F)`.

## Main results

* For a list of well-scoped factors, `bucketElim_eq_fullMarginal`: for every ordering, bucket
  elimination computes the full marginal; `prod_pendingAt_eq_marginal`: stopping before the first
  variable gives its marginal.
* `order_le_of_mem_scope_of_mem_pendingAt`: the bucket of `v` holds the pending factors whose
  highest-ranked variable is `v`; `eq_or_lt_and_adj_of_mem_scope_of_mem_bucket`: its other
  variables are earlier neighbours of `v` in the induced graph.
* `card_insert_message_scope_le`, `card_message_scope_le`: a bucket has at most `w* + 1` variables
  and its message at most `w*`.
* `bucketElimM_time`, `bucketElimM_time_le`: the number of semiring operations, exactly and at most
  `(|F| + 2 n) k ^ (w* + 1) + (|F| + n)` when every domain has at most `k` values;
  `tableEntries_le`: when also `1 ≤ k`, at most `(|F| + n) k ^ (w* + 1)` entries, counting
  assignments to declared scopes (the table entries of well-scoped factors and their messages).

## Cost model

The charged primitives are the operations of `R`: one unit for each addition and each
multiplication. Evaluating a factor at an assignment, updating an assignment,
computing scopes and splitting the pending factors into the bucket and the rest are free.
Eliminating `v` with a bucket of `j` factors charges for tabulating the message over its declared
scope: one entry for each assignment of that declared scope `U`, that is `∏ w ∈ U, |D w|` entries,
each computed from its definition with
`|D v| * (j - 1)` multiplications (one product of the `j` bucket values for each value of `v`) and
`|D v| - 1` additions, with truncated subtraction, so an empty product or sum is free
(`entryCost`, `stepCost`). For well-scoped bucket factors the message is well scoped, so those
declared-scope entries are its table entries. After the last elimination the remaining factors,
all with empty scope, are multiplied at a cost of one unit fewer than their number. This is the
computation of Dechter's
bucket elimination: the bucket's function is recorded on every tuple of its scope (Section 4.1,
Eq. (7) and Fig. 17; Section 11, Fig. 31), the quantity Section 4.2 counts as the time of a bucket.
`entryM` performs exactly these operations for one entry, one tick each, and returns the entry
(`entryM_ret`, `entryM_time`); it certifies one entry, not the whole table. The Lean fold in
`bucketElimM` appends the message as a function and charges `stepCost`; it does not materialize
the table or call `entryM` for every tuple, so evaluating nested message functions can recompute
earlier entries. Space is counted separately, as declared-scope table entries
(`tableEntries_le`).

## References

* R. Dechter, *Bucket elimination: a unifying framework for reasoning*, Artificial Intelligence
  113 (1999), 41-85.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.GraphicalModels.BucketElimination

open Finset Cslib.Algorithms.Lean TimeM

variable {V : Type*} {D : V → Type*} {R : Type*}

/-- **Factor.** A factor over the variables `V`, with domains `D v` and values in `R`, is a finite
set of variables, its scope, with a value in `R` at every assignment of all the variables. A
well-scoped factor (`Factor.WellScoped`) is a table on the assignments of its scope. -/
structure Factor (D : V → Type*) (R : Type*) where
  /-- The variables the factor mentions. -/
  scope : Finset V
  /-- The value of the factor at an assignment of all the variables. -/
  fn : (∀ v, D v) → R

/-- **Well-scoped factor.** A factor is well scoped when its value depends only on the variables
of its scope: two assignments that agree on the scope give the same value. -/
def Factor.WellScoped (f : Factor D R) : Prop :=
  DependsOn f.fn (f.scope : Set V)

/-- **Primal graph.** The interaction graph of a list $F$ of factors: two distinct variables are
adjacent when some factor of $F$ has both in its scope. -/
def primalGraph (F : List (Factor D R)) : SimpleGraph V where
  Adj u w := u ≠ w ∧ ∃ f ∈ F, u ∈ f.scope ∧ w ∈ f.scope
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hf => ⟨hf.1, hf.2.2, hf.2.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [DecidableEq V] [∀ v, Fintype (D v)] [CommSemiring R]

/-- **Full marginal.** For a list $F$ of factors with values in a commutative semiring, the sum
over all assignments $x$ of the variables of the product of the values $f(x)$ of the factors $f$
of $F$. -/
def fullMarginal [Fintype V] (F : List (Factor D R)) : R :=
  ∑ x : (∀ v, D v), (F.map fun f => f.fn x).prod

/-- **Message.** For a variable $v$ and a list $B$ of factors, the message of $B$ for $v$ is the
factor whose scope is the union of the scopes of the factors of $B$ without $v$, and whose value at
an assignment $x$ is the sum, over the values $a$ of $v$, of the product of the values of the
factors of $B$ at $x$ with $v$ set to $a$. -/
def message (v : V) (B : List (Factor D R)) : Factor D R where
  scope := ((B.map Factor.scope).foldr (· ∪ · : Finset V → Finset V → Finset V) ∅).erase v
  fn x := ∑ a : D v, (B.map fun f => f.fn (Function.update x v a)).prod

/-- **Elimination step.** Eliminating a variable $v$ from a list $P$ of factors keeps, in order,
the factors whose scope does not contain $v$, and appends the message for $v$ of the factors whose
scope contains $v$, the bucket of $v$ in $P$. -/
def eliminate (v : V) (P : List (Factor D R)) : List (Factor D R) :=
  P.filter (fun f => v ∉ f.scope) ++ [message v (P.filter fun f => v ∈ f.scope)]

variable {n : ℕ}

/-- **Pending factors.** For an ordering of the variables, a list $F$ of factors and a variable
$v$, the factors obtained from $F$ by eliminating, from the highest rank down, every variable
ranked above $v$: the factors pending just before $v$ is eliminated. -/
def pendingAt (order : V ≃ Fin n) (F : List (Factor D R)) (v : V) : List (Factor D R) :=
  ((List.finRange n).reverse.filter fun i => order v < i).foldl
    (fun P i => eliminate (order.symm i) P) F

/-- **Bucket.** For an ordering of the variables, a list of factors and a variable $v$, the bucket
of $v$ is the list of the factors pending just before $v$ is eliminated whose scope contains $v$. -/
def bucket (order : V ≃ Fin n) (F : List (Factor D R)) (v : V) : List (Factor D R) :=
  (pendingAt order F v).filter fun f => v ∈ f.scope

/-- **Bucket elimination.** For an ordering of the variables, a list $F$ of factors and an
assignment $x$: eliminate every variable from $F$, from the highest rank to the lowest, and return
the product of the values at $x$ of the factors left. -/
def bucketElim (order : V ≃ Fin n) (F : List (Factor D R)) (x : ∀ v, D v) : R :=
  (((List.finRange n).reverse.foldl (fun P i => eliminate (order.symm i) P) F).map
    fun f => f.fn x).prod

/-- **Cost of a message entry.** One entry of the message of a bucket of $j$ factors for a
variable with $d$ values costs $d (j - 1)$ multiplications and $d - 1$ additions, with truncated
subtraction. -/
def entryCost (d j : ℕ) : ℕ := d * (j - 1) + (d - 1)

/-- **Cost of an elimination step.** Eliminating $v$ from a list $P$ of factors charges the
tabulated-message cost over the message's declared scope: one entry for each assignment of that
declared scope, each at the cost of one entry. -/
def stepCost (v : V) (P : List (Factor D R)) : ℕ :=
  (∏ w ∈ (message v (P.filter fun f => v ∈ f.scope)).scope, Fintype.card (D w)) *
    entryCost (Fintype.card (D v)) (P.filter fun f => v ∈ f.scope).length

/-- **Timed bucket elimination.** Bucket elimination with a counted cost: for each variable, from
the highest rank to the lowest, it charges the cost of the elimination step and eliminates the
variable; then it charges one unit fewer than the number of factors left and returns the product of
their values at the assignment $x$. The charge is the tabulated-message cost of the cost model;
the fold itself appends message functions rather than materializing their tables. -/
def bucketElimM (order : V ≃ Fin n) (F : List (Factor D R)) (x : ∀ v, D v) : TimeM ℕ R :=
  TimeM.bind ((List.finRange n).reverse.foldlM
    (fun P i => do
      ✓[stepCost (order.symm i) P]
      pure (eliminate (order.symm i) P)) F) fun P => do
  ✓[P.length - 1]
  pure ((P.map fun f => f.fn x).prod)

/-- **Timed product.** The product of a list of values of a commutative semiring, computed from
the right with one tick per multiplication: a list of length $j$ costs $j - 1$. -/
def prodM : List R → TimeM ℕ R
  | [] => pure 1
  | [a] => pure a
  | a :: b :: l => do
      let p ← prodM (b :: l)
      ✓
      pure (a * p)

/-- **Timed message entry.** For a variable $v$, a list $B$ of factors, an assignment $x$ and a
list of values of $v$: the sum, over the listed values $a$, of the products of the values of the
factors of $B$ at $x$ with $v$ set to $a$, each product computed by `prodM`, with one tick per
addition. -/
noncomputable def entryM (v : V) (B : List (Factor D R)) (x : ∀ w, D w) :
    List (D v) → TimeM ℕ R
  | [] => pure 0
  | [a] => prodM (B.map fun f => f.fn (Function.update x v a))
  | a :: b :: l => do
      let p ← prodM (B.map fun f => f.fn (Function.update x v a))
      let s ← entryM v B x (b :: l)
      ✓
      pure (p + s)

private theorem be_b_mem_foldr_union {W : Type*} [DecidableEq W]
    (L : List (Finset W)) (g : Finset W) (i : W) :
    g ∈ L → i ∈ g → i ∈ L.foldr (fun s t : Finset W => s ∪ t) ∅ := by
  induction L with
  | nil =>
    intro hg _
    simp at hg
  | cons hd tl ih =>
    intro hg hi
    simp only [List.mem_cons] at hg
    simp only [List.foldr_cons, Finset.mem_union]
    rcases hg with rfl | hmem
    · exact Or.inl hi
    · exact Or.inr (ih hmem hi)

/-- **Messages of well-scoped factors are well scoped.** For a variable $v$ and a list $B$ of
well-scoped factors, the message of $B$ for $v$ is well scoped. -/
theorem wellScoped_message (v : V) {B : List (Factor D R)} (hB : ∀ f ∈ B, f.WellScoped) :
    (message v B).WellScoped := by
  intro x y hxy
  simp only [message]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hmap : (B.map fun f => f.fn (Function.update x v a)) =
      (B.map fun f => f.fn (Function.update y v a)) := by
    refine List.map_congr_left fun f hf => ?_
    refine hB f hf fun i hi => ?_
    by_cases hiv : i = v
    · subst hiv
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hiv, Function.update_of_ne hiv]
      have hiF : i ∈ f.scope := Finset.mem_coe.mp hi
      have hm : f.scope ∈ B.map Factor.scope := List.mem_map.mpr ⟨f, hf, rfl⟩
      have hfold := be_b_mem_foldr_union (B.map Factor.scope) f.scope i hm hiF
      have hiS : i ∈ (message v B).scope := by
        simp only [message, Finset.mem_erase]
        exact ⟨hiv, hfold⟩
      exact hxy i (Finset.mem_coe.mpr hiS)
  rw [hmap]

private theorem be_b_elim_sum_step {W : Type*} {E : W → Type*} {S : Type*}
    [DecidableEq W] [Fintype W] [∀ w, Fintype (E w)] [∀ w, DecidableEq (E w)]
    [CommSemiring S] (v : W) (P : List (Factor E S)) (T : Finset W)
    (z : ∀ w, E w) (hv : v ∈ T) (hP : ∀ f ∈ P, f.WellScoped) :
    ∑ y ∈ Finset.univ.filter (fun y : ∀ w, E w => ∀ u ∉ T, y u = z u),
        (P.map fun f => f.fn y).prod =
      ∑ y ∈ Finset.univ.filter (fun y : ∀ w, E w => ∀ u ∉ T.erase v, y u = z u),
        ((eliminate v P).map fun f => f.fn y).prod := by
  have helim : eliminate v P = P.filter (fun f => v ∉ f.scope) ++
      [message v (P.filter fun f => v ∈ f.scope)] := rfl
  have hperm : List.Perm
      (P.filter (fun f => v ∉ f.scope) ++ P.filter (fun f => v ∈ f.scope)) P := by
    have h := List.filter_append_perm (fun f : Factor E S => decide (v ∉ f.scope)) P
    simpa only [decide_not, Bool.not_not] using h
  have hRside : (∑ y ∈ Finset.univ.filter
      (fun y : ∀ w, E w => ∀ u ∉ T.erase v, y u = z u),
        ((eliminate v P).map fun f => f.fn y).prod) =
      ∑ y ∈ Finset.univ.filter (fun y : ∀ w, E w => ∀ u ∉ T.erase v, y u = z u),
        ∑ a, (P.map fun f => f.fn (Function.update y v a)).prod := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [helim, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    have hmsg : (message v (P.filter fun f => v ∈ f.scope)).fn y =
        ∑ a, ((P.filter fun f => v ∈ f.scope).map
          fun f => f.fn (Function.update y v a)).prod := rfl
    rw [hmsg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hO : ((P.filter fun f => v ∉ f.scope).map fun f => f.fn y).prod =
        ((P.filter fun f => v ∉ f.scope).map
          fun f => f.fn (Function.update y v a)).prod := by
      refine congrArg List.prod (List.map_congr_left fun f hf => ?_)
      have hfP : f ∈ P := (List.mem_filter.mp hf).1
      have hvf : v ∉ f.scope := of_decide_eq_true (List.mem_filter.mp hf).2
      refine hP f hfP fun i hi => ?_
      have hiF : i ∈ f.scope := Finset.mem_coe.mp hi
      have hiv : i ≠ v := by
        rintro rfl
        exact hvf hiF
      rw [Function.update_of_ne hiv]
    rw [hO, ← List.prod_append, ← List.map_append]
    exact List.Perm.prod_eq (List.Perm.map _ hperm)
  have hLside : (∑ y ∈ Finset.univ.filter (fun y : ∀ w, E w => ∀ u ∉ T, y u = z u),
      (P.map fun f => f.fn y).prod) =
      ∑ y ∈ Finset.univ.filter (fun y : ∀ w, E w => ∀ u ∉ T.erase v, y u = z u),
        ∑ a, (P.map fun f => f.fn (Function.update y v a)).prod := by
    have hbij : (∑ p ∈ (Finset.univ.filter
        (fun y : ∀ w, E w => ∀ u ∉ T.erase v, y u = z u) ×ˢ Finset.univ),
        (P.map fun f => f.fn (Function.update p.1 v p.2)).prod) =
        ∑ y ∈ Finset.univ.filter (fun y : ∀ w, E w => ∀ u ∉ T, y u = z u),
          (P.map fun f => f.fn y).prod := by
      refine Finset.sum_nbij' (fun p : (∀ w, E w) × E v => Function.update p.1 v p.2)
        (fun y : ∀ w, E w => (Function.update y v (z v), y v)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_product] at hp
        obtain ⟨hyp1, -⟩ := hp
        simp only [Finset.mem_filter] at hyp1 ⊢
        obtain ⟨-, hya⟩ := hyp1
        refine ⟨Finset.mem_univ _, ?_⟩
        intro u huT
        have huv : u ≠ v := by
          rintro rfl
          exact huT hv
        have huE : u ∉ T.erase v :=
          fun hmem => huT (Finset.mem_of_mem_erase hmem)
        rw [Function.update_of_ne huv]
        exact hya u huE
      · intro y hy
        simp only [Finset.mem_filter] at hy
        obtain ⟨-, hya⟩ := hy
        simp only [Finset.mem_product, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        intro u huE
        by_cases huv : u = v
        · subst huv
          rw [Function.update_self]
        · rw [Function.update_of_ne huv]
          exact hya u (fun huT => huE (Finset.mem_erase.mpr ⟨huv, huT⟩))
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter] at hp
        obtain ⟨⟨-, hya⟩, -⟩ := hp
        have hyv : p.1 v = z v := hya v (Finset.notMem_erase v T)
        change (Function.update (Function.update p.1 v p.2) v (z v),
          Function.update p.1 v p.2 v) = p
        rw [Function.update_self, Function.update_idem, ← hyv, Function.update_eq_self]
      · intro y _
        change Function.update (Function.update y v (z v)) v (y v) = y
        rw [Function.update_idem, Function.update_eq_self]
      · intro p _
        rfl
    rw [← hbij, Finset.sum_product]
  exact hLside.trans hRside.symm

private theorem be_b_elim_sum_run {W : Type*} {E : W → Type*} {S : Type*}
    [DecidableEq W] [Fintype W] [∀ w, Fintype (E w)] [∀ w, DecidableEq (E w)]
    [CommSemiring S] {n : ℕ} (order : W ≃ Fin n) (l : List (Fin n))
    (T : Finset W) (P : List (Factor E S)) (z : ∀ w, E w) :
    l.Nodup → (∀ i ∈ l, order.symm i ∈ T) → (∀ f ∈ P, f.WellScoped) →
    ∑ y ∈ Finset.univ.filter (fun y : ∀ w, E w => ∀ u ∉ T, y u = z u),
        (P.map fun f => f.fn y).prod =
      ∑ y ∈ Finset.univ.filter (fun y : ∀ w, E w =>
          ∀ u ∉ T.filter (fun u => order u ∉ l), y u = z u),
        ((l.foldl (fun P i => eliminate (order.symm i) P) P).map
          fun f => f.fn y).prod := by
  suffices hgen : ∀ (T : Finset W) (P : List (Factor E S)), l.Nodup →
      (∀ i ∈ l, order.symm i ∈ T) → (∀ f ∈ P, f.WellScoped) →
      (∑ y ∈ Finset.univ.filter (fun y : ∀ w, E w => ∀ u ∉ T, y u = z u),
        (P.map fun f => f.fn y).prod =
      ∑ y ∈ Finset.univ.filter (fun y : ∀ w, E w =>
          ∀ u ∉ T.filter (fun u => order u ∉ l), y u = z u),
        ((l.foldl (fun P i => eliminate (order.symm i) P) P).map
          fun f => f.fn y).prod) by
    exact hgen T P
  clear T P
  induction l with
  | nil =>
    intro T P _ _ _
    have hS : T.filter (fun u => order u ∉ ([] : List (Fin n))) = T :=
      Finset.filter_true_of_mem (fun u _ => by simp)
    rw [List.foldl_nil, hS]
  | cons hd tl ih =>
    intro T P hl hsub hP
    rw [List.nodup_cons] at hl
    obtain ⟨hdFresh, tlNodup⟩ := hl
    have hmemT : order.symm hd ∈ T := hsub hd (List.mem_cons.mpr (Or.inl rfl))
    have hstep := be_b_elim_sum_step (order.symm hd) P T z hmemT hP
    have hsub' : ∀ i ∈ tl, order.symm i ∈ T.erase (order.symm hd) := by
      intro i hi
      have hmem : order.symm i ∈ T := hsub i (List.mem_cons.mpr (Or.inr hi))
      have hne : i ≠ hd := by
        rintro rfl
        exact hdFresh hi
      have hsym : order.symm i ≠ order.symm hd := by
        intro hcon
        apply hne
        have h2 := congrArg order hcon
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
      exact Finset.mem_erase.mpr ⟨hsym, hmem⟩
    have hP' : ∀ f ∈ eliminate (order.symm hd) P, f.WellScoped := by
      intro f hf
      have helimW : eliminate (order.symm hd) P =
          P.filter (fun f => order.symm hd ∉ f.scope) ++
            [message (order.symm hd)
              (P.filter fun f => order.symm hd ∈ f.scope)] := rfl
      rw [helimW, List.mem_append] at hf
      rcases hf with hfO | hfm
      · rw [List.mem_filter] at hfO
        exact hP f hfO.1
      · rw [List.mem_singleton] at hfm
        subst hfm
        apply wellScoped_message
        intro g hg
        rw [List.mem_filter] at hg
        exact hP g hg.1
    have htail := ih (T.erase (order.symm hd)) (eliminate (order.symm hd) P)
      tlNodup hsub' hP'
    have hSeq : T.filter (fun u => order u ∉ hd :: tl) =
        (T.erase (order.symm hd)).filter (fun u => order u ∉ tl) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons]
      constructor
      · rintro ⟨huT, h⟩
        have hne : order u ≠ hd := fun hcon => h (Or.inl hcon)
        have hntl : order u ∉ tl := fun hcon => h (Or.inr hcon)
        refine ⟨⟨?_, huT⟩, hntl⟩
        intro hcon
        have h2 := congrArg order hcon
        rw [Equiv.apply_symm_apply] at h2
        exact hne h2
      · rintro ⟨⟨hune, huT⟩, hntl⟩
        refine ⟨huT, ?_⟩
        intro hcon
        rcases hcon with hhd | htl
        · have h2 := congrArg order.symm hhd
          rw [Equiv.symm_apply_apply] at h2
          exact hune h2
        · exact hntl htl
    rw [List.foldl_cons, hSeq]
    exact hstep.trans htail

/-- **Bucket elimination computes the full marginal, for every ordering.** Let $R$ be a
commutative semiring and $F$ a list of well-scoped factors over finitely many variables with
finite domains. For every ordering of the variables and every assignment $x$, bucket elimination
along the ordering, evaluated at $x$, equals the full marginal of $F$: the sum over all assignments
$y$ of the product of the values $f(y)$ of the factors of $F$. Source: R. Dechter, *Bucket
elimination: a unifying framework for reasoning* (1999), Theorem 3 (p. 58) for sums of products
and Fig. 31 (p. 82) for general combination and marginalization. -/
theorem bucketElim_eq_fullMarginal [Fintype V] (order : V ≃ Fin n) {F : List (Factor D R)}
    (hF : ∀ f ∈ F, f.WellScoped) (x : ∀ v, D v) :
    bucketElim order F x = fullMarginal F := by
  classical
  have hEmpty : Finset.univ.filter (fun u => order u ∉ (List.finRange n).reverse) = ∅ := by
    apply Finset.filter_false_of_mem
    intro u _
    exact not_not_intro (List.mem_reverse.mpr (List.mem_finRange (order u)))
  have hAuniv : Finset.univ.filter (fun y : ∀ w, D w => ∀ u ∉ Finset.univ, y u = x u) =
      Finset.univ :=
    Finset.filter_true_of_mem (fun y _ u hu => absurd (Finset.mem_univ u) hu)
  have hAempty : Finset.univ.filter
      (fun y : ∀ w, D w => ∀ u ∉ (∅ : Finset V), y u = x u) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      exact funext fun u => h u (Finset.notMem_empty u)
    · intro h u _
      rw [h]
  have hrun := be_b_elim_sum_run order (List.finRange n).reverse Finset.univ F x
    (List.nodup_reverse.mpr (List.nodup_finRange n)) (fun i _ => Finset.mem_univ _)
    hF
  rw [hAuniv, hEmpty, hAempty, Finset.sum_singleton] at hrun
  exact hrun.symm

/-- **Bucket elimination computes the marginal of the first variable.** Let $F$ be a list of
well-scoped factors and let the variable $v$ be ranked first by an ordering of the variables. For
every assignment $x$, the product of the values at $x$ of the factors pending just before $v$ is
eliminated equals the marginal of $F$ at the value $x(v)$: the sum, over the assignments $y$ with
$y(v) = x(v)$, of the product of the values $f(y)$ of the factors of $F$. Source: Dechter (1999),
Theorem 3 (p. 58), for an ordering that starts with the queried variable. -/
theorem prod_pendingAt_eq_marginal [Fintype V] [∀ w, DecidableEq (D w)] (order : V ≃ Fin n)
    {F : List (Factor D R)} (hF : ∀ f ∈ F, f.WellScoped) {v : V}
    (hv : ∀ u, order v ≤ order u) (x : ∀ w, D w) :
    ((pendingAt order F v).map fun f => f.fn x).prod =
      ∑ y ∈ univ.filter (fun y : ∀ w, D w => y v = x v), (F.map fun f => f.fn y).prod := by
  have hsub : ∀ i ∈ (List.finRange n).reverse.filter (fun i => order v < i),
      order.symm i ∈ Finset.univ.erase v := by
    intro i hi
    rw [List.mem_filter] at hi
    obtain ⟨-, hdec⟩ := hi
    have hlt : order v < i := of_decide_eq_true hdec
    have hne : order.symm i ≠ v := by
      intro hcon
      have h2 := congrArg order hcon
      rw [Equiv.apply_symm_apply] at h2
      rw [h2] at hlt
      simp at hlt
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have hEmpty : (Finset.univ.erase v).filter
      (fun u => order u ∉ (List.finRange n).reverse.filter fun i => order v < i) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u
    simp only [Finset.mem_filter, Finset.mem_erase]
    intro hcon
    obtain ⟨⟨hune, -⟩, hnotin⟩ := hcon
    by_cases huv : u = v
    · exact hune huv
    · have hle : order v ≤ order u := hv u
      have hne2 : order v ≠ order u := by
        intro hcon2
        have h3 := congrArg order.symm hcon2
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h3
        exact huv h3.symm
      have hlt : order v < order u := lt_of_le_of_ne hle hne2
      have hmem : order u ∈ (List.finRange n).reverse.filter fun i => order v < i := by
        apply List.mem_filter.mpr
        refine ⟨List.mem_reverse.mpr (List.mem_finRange (order u)), ?_⟩
        exact decide_eq_true hlt
      exact hnotin hmem
  have hAeq : Finset.univ.filter (fun y : ∀ w, D w => ∀ u ∉ Finset.univ.erase v, y u = x u) =
      Finset.univ.filter (fun y : ∀ w, D w => y v = x v) := by
    apply Finset.filter_congr
    intro y _
    constructor
    · intro h
      exact h v (Finset.notMem_erase v Finset.univ)
    · intro h u huE
      by_cases huv : u = v
      · subst huv
        exact h
      · have hmem : u ∈ Finset.univ.erase v :=
          Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
        exact absurd hmem huE
  have hAempty : Finset.univ.filter
      (fun y : ∀ w, D w => ∀ u ∉ (∅ : Finset V), y u = x u) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      exact funext fun u => h u (Finset.notMem_empty u)
    · intro h u _
      rw [h]
  have hrun := be_b_elim_sum_run order
    ((List.finRange n).reverse.filter fun i => order v < i) (Finset.univ.erase v) F x
    (List.Nodup.filter _ (List.nodup_reverse.mpr (List.nodup_finRange n))) hsub hF
  rw [hAeq, hEmpty, hAempty, Finset.sum_singleton] at hrun
  exact hrun.symm

private theorem be_a_mem_map_foldr_union {α : Type*} {δ : α → Type*} {ρ : Type*}
    [DecidableEq α] (B : List (Factor δ ρ)) (u : α) :
    u ∈ (B.map Factor.scope).foldr (fun s t : Finset α => s ∪ t) ∅ ↔
      ∃ g ∈ B, u ∈ g.scope := by
  induction B with
  | nil => simp
  | cons g t ih =>
      simp only [List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨g', hmem, h⟩)
        · exact ⟨g, Or.inl rfl, h⟩
        · exact ⟨g', Or.inr hmem, h⟩
      · rintro ⟨g', rfl | hmem, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨g', hmem, h⟩

private theorem be_a_mem_eliminate {α : Type*} {δ : α → Type*} {ρ : Type*}
    [DecidableEq α] [∀ v, Fintype (δ v)] [CommSemiring ρ]
    (w : α) (P : List (Factor δ ρ)) (f : Factor δ ρ) (u : α)
    (hf : f ∈ eliminate w P) (hu : u ∈ f.scope) :
    u ≠ w ∧ ∃ g ∈ P, u ∈ g.scope := by
  have hel : eliminate w P =
      P.filter (fun f => w ∉ f.scope) ++
        [message w (P.filter fun f => w ∈ f.scope)] := rfl
  rw [hel, List.mem_append] at hf
  cases hf with
  | inl hf =>
      have hmem : f ∈ P := List.mem_of_mem_filter hf
      have hscope : w ∉ f.scope := of_decide_eq_true (List.mem_filter.mp hf).2
      refine ⟨?_, f, hmem, hu⟩
      intro heq
      subst heq
      exact hscope hu
  | inr hf =>
      rw [List.mem_singleton] at hf
      subst hf
      have hmsg : (message w (P.filter fun f => w ∈ f.scope)).scope =
          (((P.filter fun f => w ∈ f.scope).map Factor.scope).foldr
            (fun s t : Finset α => s ∪ t) ∅).erase w := rfl
      rw [hmsg, Finset.mem_erase] at hu
      obtain ⟨hne, hmem⟩ := hu
      rw [be_a_mem_map_foldr_union] at hmem
      obtain ⟨g, hgmem, hug⟩ := hmem
      exact ⟨hne, g, List.mem_of_mem_filter hgmem, hug⟩

private theorem be_a_mem_foldl_scope {α : Type*} {δ : α → Type*} {ρ : Type*}
    {m : ℕ} [DecidableEq α] [∀ v, Fintype (δ v)] [CommSemiring ρ]
    (order : α ≃ Fin m) (l : List (Fin m)) (P : List (Factor δ ρ))
    (f : Factor δ ρ) (u : α)
    (hf : f ∈ l.foldl (fun P i => eliminate (order.symm i) P) P)
    (hu : u ∈ f.scope) :
    ∃ g ∈ P, u ∈ g.scope := by
  revert P f u hf hu
  induction l with
  | nil =>
      intro _ f u hf hu
      rw [List.foldl_nil] at hf
      exact ⟨f, hf, hu⟩
  | cons _ _ ih =>
      intro _ f u hf hu
      simp only [List.foldl_cons] at hf
      obtain ⟨g, hgmem, hug⟩ := ih _ _ _ hf hu
      obtain ⟨-, g', hg'mem, hug'⟩ := be_a_mem_eliminate _ _ _ _ hgmem hug
      exact ⟨g', hg'mem, hug'⟩

private theorem be_a_order_ne_of_mem_foldl {α : Type*} {δ : α → Type*} {ρ : Type*}
    {m : ℕ} [DecidableEq α] [∀ v, Fintype (δ v)] [CommSemiring ρ]
    (order : α ≃ Fin m) (l : List (Fin m)) (P : List (Factor δ ρ))
    (f : Factor δ ρ) (u : α)
    (hf : f ∈ l.foldl (fun P i => eliminate (order.symm i) P) P)
    (hu : u ∈ f.scope) (i : Fin m) (hi : i ∈ l) :
    order u ≠ i := by
  revert P f u hf hu i hi
  induction l with
  | nil =>
      intro _ _ _ _ _ _ hi
      simp at hi
  | cons j _ ih =>
      intro _ _ u hf hu _ hi
      simp only [List.foldl_cons] at hf
      rw [List.mem_cons] at hi
      cases hi with
      | inl hi =>
          rw [hi]
          obtain ⟨g, hgmem, hug⟩ := be_a_mem_foldl_scope order _ _ _ _ hf hu
          obtain ⟨hne, -⟩ := be_a_mem_eliminate _ _ _ _ hgmem hug
          have h2 : order u ≠ order (order.symm j) :=
            fun h => hne (order.injective h)
          rw [Equiv.apply_symm_apply] at h2
          exact h2
      | inr hi =>
          exact ih _ _ _ hf hu _ hi

/-- **Pending factors mention no eliminated variable.** For an ordering of the variables, a list
$F$ of factors and a variable $v$, every variable in the scope of a factor pending just before $v$
is eliminated is ranked at most $v$. So the bucket of $v$ holds exactly the pending factors whose
highest-ranked variable is $v$. Source: Dechter (1999), Fig. 17 (p. 59) and Fig. 31 (p. 82): the
bucket of $X_i$ holds the functions whose highest variable is $X_i$. -/
theorem order_le_of_mem_scope_of_mem_pendingAt (order : V ≃ Fin n) (F : List (Factor D R))
    {v u : V} {f : Factor D R} (hf : f ∈ pendingAt order F v) (hu : u ∈ f.scope) :
    order u ≤ order v := by
  by_contra hcon
  have hlt : order v < order u := not_le.mp hcon
  have hfold : pendingAt order F v =
      ((List.finRange n).reverse.filter fun i => order v < i).foldl
        (fun P i => eliminate (order.symm i) P) F := rfl
  rw [hfold] at hf
  have hmem : order u ∈ (List.finRange n).reverse.filter fun i => order v < i := by
    simp only [List.mem_filter, List.mem_reverse, decide_eq_true_eq]
    exact ⟨List.mem_finRange _, hlt⟩
  have hne := be_a_order_ne_of_mem_foldl order _ F f u hf hu _ hmem
  exact hne rfl

private theorem be_ab_le_foldl {W : Type*} {m : ℕ} (order : W ≃ Fin m)
    (H : SimpleGraph W) (l : List (Fin m)) :
    H ≤ l.foldl (fun H i => SimpleGraph.fillEarlierNeighbours order H (order.symm i)) H := by
  revert H
  induction l with
  | nil => intro _; exact le_rfl
  | cons j _ ih =>
      intro H
      simp only [List.foldl_cons]
      have h1 : H ≤ SimpleGraph.fillEarlierNeighbours order H (order.symm j) := by
        unfold SimpleGraph.fillEarlierNeighbours
        exact le_sup_left
      exact le_trans h1 (ih _)

private theorem be_ab_adj_foldl_of_forall_le {W : Type*} {m : ℕ} (order : W ≃ Fin m)
    (H : SimpleGraph W) (l : List (Fin m)) (w u : W)
    (h : ∀ j ∈ l, j ≤ order w) :
    (l.foldl (fun H i => SimpleGraph.fillEarlierNeighbours order H (order.symm i)) H).Adj w u ↔
      H.Adj w u := by
  revert H h
  induction l with
  | nil => intro _ _; exact Iff.rfl
  | cons j t ih =>
      intro H h
      have hj : j ≤ order w := h j (by simp)
      have htail : ∀ k ∈ t, k ≤ order w := fun k hk => h k (List.mem_cons_of_mem _ hk)
      simp only [List.foldl_cons]
      rw [ih _ htail, SimpleGraph.fillEarlierNeighbours_adj]
      constructor
      · rintro (hadj | ⟨-, hlt, -, -, -⟩)
        · exact hadj
        · rw [Equiv.apply_symm_apply] at hlt
          exact absurd hlt (not_lt.mpr hj)
      · exact Or.inl

private theorem be_ab_isClique_foldl {W : Type*} {m : ℕ} (order : W ≃ Fin m)
    (H : SimpleGraph W) (l : List (Fin m)) (hpair : l.Pairwise (· > ·))
    (i : Fin m) (hi : i ∈ l) :
    (l.foldl (fun H i => SimpleGraph.fillEarlierNeighbours order H (order.symm i)) H).IsClique
      {u | order u < i ∧
        (l.foldl (fun H i => SimpleGraph.fillEarlierNeighbours order H (order.symm i)) H).Adj
          (order.symm i) u} := by
  revert H hpair hi
  induction l with
  | nil => intro _ _ hi; simp at hi
  | cons j t ih =>
      intro H hpair hi
      rw [List.pairwise_cons] at hpair
      obtain ⟨hlt_head, hlt⟩ := hpair
      rw [List.mem_cons] at hi
      cases hi with
      | inl hi =>
          rw [hi]
          simp only [List.foldl_cons]
          have hle : ∀ k ∈ t, k ≤ order (order.symm j) := by
            intro k hk
            rw [Equiv.apply_symm_apply]
            exact le_of_lt (hlt_head k hk)
          rw [SimpleGraph.isClique_iff]
          intro x hx y hy hne
          obtain ⟨hxo, hxadj⟩ := hx
          obtain ⟨hyo, hyadj⟩ := hy
          rw [be_ab_adj_foldl_of_forall_le order _ t _ _ hle] at hxadj
          rw [be_ab_adj_foldl_of_forall_le order _ t _ _ hle] at hyadj
          rw [SimpleGraph.fillEarlierNeighbours_adj] at hxadj
          rw [SimpleGraph.fillEarlierNeighbours_adj] at hyadj
          have hxH : H.Adj (order.symm j) x := by
            cases hxadj with
            | inl hadj => exact hadj
            | inr h2 =>
                obtain ⟨-, hlt2, -, -, -⟩ := h2
                rw [Equiv.apply_symm_apply] at hlt2
                exact absurd hlt2 (lt_irrefl _)
          have hyH : H.Adj (order.symm j) y := by
            cases hyadj with
            | inl hadj => exact hadj
            | inr h2 =>
                obtain ⟨-, hlt2, -, -, -⟩ := h2
                rw [Equiv.apply_symm_apply] at hlt2
                exact absurd hlt2 (lt_irrefl _)
          have h1adj :
              (SimpleGraph.fillEarlierNeighbours order H (order.symm j)).Adj x y := by
            rw [SimpleGraph.fillEarlierNeighbours_adj]
            refine Or.inr ⟨hne, ?_, ?_, hxH, hyH⟩
            · rw [Equiv.apply_symm_apply]
              exact hxo
            · rw [Equiv.apply_symm_apply]
              exact hyo
          exact (be_ab_le_foldl order _ t) h1adj
      | inr hi =>
          simp only [List.foldl_cons]
          exact ih _ hlt hi

private theorem be_ab_isClique_scope_run {W : Type*} {δ : W → Type*} {ρ : Type*}
    {m : ℕ} [DecidableEq W] [∀ v, Fintype (δ v)] [CommSemiring ρ]
    (order : W ≃ Fin m) (H : SimpleGraph W) (L : List (Fin m))
    (hL : L.Pairwise (· > ·)) (l : List (Fin m)) (hl : l.Pairwise (· > ·))
    (hsub : ∀ a ∈ l, a ∈ L) (P : List (Factor δ ρ))
    (hclique : ∀ g ∈ P,
      (L.foldl (fun H i => SimpleGraph.fillEarlierNeighbours order H (order.symm i)) H).IsClique
        (g.scope : Set W))
    (hrank : ∀ g ∈ P, ∀ u ∈ g.scope, order u ∈ l ∨ ∀ j ∈ l, order u < j) :
    ∀ f ∈ l.foldl (fun P i => eliminate (order.symm i) P) P,
      (L.foldl (fun H i => SimpleGraph.fillEarlierNeighbours order H (order.symm i)) H).IsClique
        (f.scope : Set W) := by
  revert P hclique hrank hl hsub
  induction l with
  | nil =>
      intro _ _ _ hclique _ f hf
      rw [List.foldl_nil] at hf
      exact hclique f hf
  | cons a t ih =>
      intro hl hsub P hclique hrank
      rw [List.pairwise_cons] at hl
      obtain ⟨hlt_head, hlt⟩ := hl
      have hsubt : ∀ b ∈ t, b ∈ L := fun b hb => hsub b (List.mem_cons_of_mem _ hb)
      have haL : a ∈ L := hsub a (by simp)
      simp only [List.foldl_cons]
      have hclique' : ∀ g ∈ eliminate (order.symm a) P,
          (L.foldl (fun H i =>
            SimpleGraph.fillEarlierNeighbours order H (order.symm i)) H).IsClique
            (g.scope : Set W) := by
        intro g hg
        have hel : eliminate (order.symm a) P =
            P.filter (fun f => order.symm a ∉ f.scope) ++
              [message (order.symm a) (P.filter fun f => order.symm a ∈ f.scope)] := rfl
        rw [hel, List.mem_append] at hg
        cases hg with
        | inl hg => exact hclique g (List.mem_of_mem_filter hg)
        | inr hg =>
            rw [List.mem_singleton] at hg
            subst hg
            have hS := be_ab_isClique_foldl order H L hL a haL
            refine SimpleGraph.IsClique.subset ?_ hS
            intro u hu
            rw [Finset.mem_coe] at hu
            have hmsg : (message (order.symm a)
                (P.filter fun f => order.symm a ∈ f.scope)).scope =
                (((P.filter fun f => order.symm a ∈ f.scope).map Factor.scope).foldr
                  (fun s t : Finset W => s ∪ t) ∅).erase (order.symm a) := rfl
            rw [hmsg, Finset.mem_erase] at hu
            obtain ⟨hne, hmem⟩ := hu
            rw [be_a_mem_map_foldr_union] at hmem
            obtain ⟨g, hgmem, hug⟩ := hmem
            have hgP : g ∈ P := List.mem_of_mem_filter hgmem
            have hwg : order.symm a ∈ g.scope :=
              of_decide_eq_true (List.mem_filter.mp hgmem).2
            have hclg := hclique g hgP
            rw [SimpleGraph.isClique_iff] at hclg
            have hadj :
                (L.foldl (fun H i =>
                  SimpleGraph.fillEarlierNeighbours order H (order.symm i)) H).Adj
                  (order.symm a) u :=
              hclg (Finset.mem_coe.mpr hwg) (Finset.mem_coe.mpr hug) hne.symm
            have hlt_a : order u < a := by
              cases hrank g hgP u hug with
              | inl hmem2 =>
                  rw [List.mem_cons] at hmem2
                  cases hmem2 with
                  | inl heq =>
                      exfalso
                      have h2 : order u = order (order.symm a) := by
                        rw [heq, Equiv.apply_symm_apply]
                      have heq2 : u = order.symm a := order.injective h2
                      subst heq2
                      exact hne rfl
                  | inr hmem2 => exact hlt_head _ hmem2
              | inr hall => exact hall a (by simp)
            exact ⟨hlt_a, hadj⟩
      have hrank' : ∀ g ∈ eliminate (order.symm a) P, ∀ u ∈ g.scope,
          order u ∈ t ∨ ∀ j ∈ t, order u < j := by
        intro g hg u hu
        have hel : eliminate (order.symm a) P =
            P.filter (fun f => order.symm a ∉ f.scope) ++
              [message (order.symm a) (P.filter fun f => order.symm a ∈ f.scope)] := rfl
        rw [hel, List.mem_append] at hg
        cases hg with
        | inl hg =>
            have hgP : g ∈ P := List.mem_of_mem_filter hg
            have hnot : order.symm a ∉ g.scope :=
              of_decide_eq_true (List.mem_filter.mp hg).2
            cases hrank g hgP u hu with
            | inl hmem2 =>
                rw [List.mem_cons] at hmem2
                cases hmem2 with
                | inl heq =>
                    exfalso
                    have h2 : order u = order (order.symm a) := by
                      rw [heq, Equiv.apply_symm_apply]
                    have heq2 : u = order.symm a := order.injective h2
                    subst heq2
                    exact hnot hu
                | inr hmem2 => exact Or.inl hmem2
            | inr hall =>
                exact Or.inr (fun j hj => hall j (List.mem_cons_of_mem _ hj))
        | inr hg =>
            rw [List.mem_singleton] at hg
            subst hg
            have hmsg : (message (order.symm a)
                (P.filter fun f => order.symm a ∈ f.scope)).scope =
                (((P.filter fun f => order.symm a ∈ f.scope).map Factor.scope).foldr
                  (fun s t : Finset W => s ∪ t) ∅).erase (order.symm a) := rfl
            rw [hmsg, Finset.mem_erase] at hu
            obtain ⟨hne, hmem⟩ := hu
            rw [be_a_mem_map_foldr_union] at hmem
            obtain ⟨g, hgmem, hug⟩ := hmem
            have hgP : g ∈ P := List.mem_of_mem_filter hgmem
            cases hrank g hgP u hug with
            | inl hmem2 =>
                rw [List.mem_cons] at hmem2
                cases hmem2 with
                | inl heq =>
                    exfalso
                    have h2 : order u = order (order.symm a) := by
                      rw [heq, Equiv.apply_symm_apply]
                    have heq2 : u = order.symm a := order.injective h2
                    subst heq2
                    exact hne rfl
                | inr hmem2 => exact Or.inl hmem2
            | inr hall =>
                exact Or.inr (fun j hj => hall j (List.mem_cons_of_mem _ hj))
      intro f hf
      exact ih hlt hsubt _ hclique' hrank' _ hf

/-- **The variables of a bucket are earlier neighbours in the induced graph.** For an ordering of
the variables, a list $F$ of factors and a variable $v$, every variable $u$ in the scope of a
factor of the bucket of $v$ is $v$ itself, or is ranked below $v$ and adjacent to $v$ in the
induced graph, along the ordering, of the primal graph of $F$. Source: Dechter (1999), Section 4.2
(pp. 60-61): the variables appearing in a bucket coincide with the earlier neighbours of its
variable in the ordered induced graph. -/
theorem eq_or_lt_and_adj_of_mem_scope_of_mem_bucket (order : V ≃ Fin n)
    (F : List (Factor D R)) {v u : V} {f : Factor D R} (hf : f ∈ bucket order F v)
    (hu : u ∈ f.scope) :
    u = v ∨ (order u < order v ∧ (SimpleGraph.inducedGraph order (primalGraph F)).Adj v u) := by
  have hmem : f ∈ pendingAt order F v := List.mem_of_mem_filter hf
  have hv : v ∈ f.scope := of_decide_eq_true (List.mem_filter.mp hf).2
  by_cases huv : u = v
  · exact Or.inl huv
  · refine Or.inr ⟨?_, ?_⟩
    · have hle := order_le_of_mem_scope_of_mem_pendingAt order F hmem hu
      exact lt_of_le_of_ne hle (fun h => huv (order.injective h))
    · have hL : ((List.finRange n).reverse).Pairwise (· > ·) :=
        List.pairwise_reverse.mpr (List.pairwise_lt_finRange n)
      have hl : ((List.finRange n).reverse.filter fun i => order v < i).Pairwise (· > ·) :=
        hL.filter _
      have hsub : ∀ a ∈ (List.finRange n).reverse.filter (fun i => order v < i),
          a ∈ (List.finRange n).reverse :=
        fun a ha => List.mem_of_mem_filter ha
      have hfold : pendingAt order F v =
          ((List.finRange n).reverse.filter fun i => order v < i).foldl
            (fun P i => eliminate (order.symm i) P) F := rfl
      rw [hfold] at hmem
      have hclique0 : ∀ g ∈ F,
          (SimpleGraph.inducedGraph order (primalGraph F)).IsClique (g.scope : Set V) := by
        intro g hg
        rw [SimpleGraph.isClique_iff]
        intro x hx y hy hne
        rw [Finset.mem_coe] at hx
        rw [Finset.mem_coe] at hy
        exact SimpleGraph.le_inducedGraph order (primalGraph F) ⟨hne, g, hg, hx, hy⟩
      have hrank0 : ∀ g ∈ F, ∀ u ∈ g.scope,
          order u ∈ (List.finRange n).reverse.filter (fun i => order v < i) ∨
            ∀ j ∈ (List.finRange n).reverse.filter (fun i => order v < i), order u < j := by
        intro _ _ w _
        by_cases h : order v < order w
        · refine Or.inl ?_
          simp only [List.mem_filter, List.mem_reverse, decide_eq_true_eq]
          exact ⟨List.mem_finRange _, h⟩
        · refine Or.inr (fun j hj => ?_)
          have hle : order w ≤ order v := not_lt.mp h
          have hlt2 : order v < j := of_decide_eq_true (List.mem_filter.mp hj).2
          exact lt_of_le_of_lt hle hlt2
      have hcl := be_ab_isClique_scope_run order (primalGraph F) _ hL _ hl hsub F
        hclique0 hrank0 f hmem
      rw [SimpleGraph.isClique_iff] at hcl
      exact hcl (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hu) (Ne.symm huv)

/-- **A bucket has at most $w^* + 1$ variables.** Let $w^*$ be the induced width of an ordering
for the primal graph of a list $F$ of factors. For every variable $v$, the scope of the message of
the bucket of $v$ together with $v$, the variables of the bucket's product before $v$ is summed
out, has at most $w^* + 1$ elements. Source: Dechter (1999), Section 4.2 (p. 58) and Theorem 4
(p. 61). -/
theorem card_insert_message_scope_le [Fintype V] (order : V ≃ Fin n) (F : List (Factor D R))
    (v : V) :
    (insert v (message v (bucket order F v)).scope).card ≤
      SimpleGraph.inducedWidth order (primalGraph F) + 1 := by
  classical
  have hsub : (message v (bucket order F v)).scope ⊆
      Finset.univ.filter fun u => order u < order v ∧
        (SimpleGraph.inducedGraph order (primalGraph F)).Adj v u := by
    intro u hu
    rw [Finset.mem_filter]
    have hmsg : (message v (bucket order F v)).scope =
        (((bucket order F v).map Factor.scope).foldr
          (fun s t : Finset V => s ∪ t) ∅).erase v := rfl
    rw [hmsg, Finset.mem_erase] at hu
    obtain ⟨hne, hmem⟩ := hu
    rw [be_a_mem_map_foldr_union] at hmem
    obtain ⟨g, hgmem, hug⟩ := hmem
    have h2 := eq_or_lt_and_adj_of_mem_scope_of_mem_bucket order F hgmem hug
    cases h2 with
    | inl heq => exact absurd heq hne
    | inr hlt => exact ⟨Finset.mem_univ u, hlt⟩
  have h1 := Finset.card_insert_le v (message v (bucket order F v)).scope
  have h2c := Finset.card_le_card hsub
  have h3 : (Finset.univ.filter fun u => order u < order v ∧
      (SimpleGraph.inducedGraph order (primalGraph F)).Adj v u).card ≤
      SimpleGraph.inducedWidth order (primalGraph F) := by
    unfold SimpleGraph.inducedWidth
    exact Finset.le_sup (s := Finset.univ)
      (f := fun v => (Finset.univ.filter fun u => order u < order v ∧
        (SimpleGraph.inducedGraph order (primalGraph F)).Adj v u).card)
      (Finset.mem_univ v)
  omega

/-- **A message has at most $w^*$ variables.** Let $w^*$ be the induced width of an ordering for
the primal graph of a list $F$ of factors. For every variable $v$, the message of the bucket of
$v$ has a scope of at most $w^*$ variables. Source: Dechter (1999), Section 4.2 (p. 58): the arity
of the recorded function is the number of variables in the bucket, excluding the bucket's
variable. -/
theorem card_message_scope_le [Fintype V] (order : V ≃ Fin n) (F : List (Factor D R)) (v : V) :
    (message v (bucket order F v)).scope.card ≤
      SimpleGraph.inducedWidth order (primalGraph F) := by
  have h3 := card_insert_message_scope_le order F v
  have hnot : v ∉ (message v (bucket order F v)).scope := by
    have hmsg : (message v (bucket order F v)).scope =
        (((bucket order F v).map Factor.scope).foldr
          (fun s t : Finset V => s ∪ t) ∅).erase v := rfl
    rw [hmsg]
    exact Finset.notMem_erase v _
  have heq := Finset.card_insert_of_notMem hnot
  omega

private theorem be_c_run_ret {W : Type*} {E : W → Type*} {S : Type*} [DecidableEq W]
    [∀ w, Fintype (E w)] [CommSemiring S] (order : W ≃ Fin n) (F : List (Factor E S))
    (l : List (Fin n)) :
    (l.foldlM (fun P i => do
      ✓[stepCost (order.symm i) P]
      pure (eliminate (order.symm i) P)) F).ret =
      l.foldl (fun P i => eliminate (order.symm i) P) F := by
  induction l generalizing F with
  | nil => simp only [List.foldlM_nil, TimeM.ret_pure, List.foldl_nil]
  | cons i l ih =>
      simp only [List.foldlM_cons, TimeM.ret_bind, TimeM.ret_pure, ih, List.foldl_cons]

/-- **Timed bucket elimination returns the result of bucket elimination.** For an ordering of the
variables, a list $F$ of factors and an assignment $x$, the value returned by timed bucket
elimination is that of bucket elimination. -/
theorem bucketElimM_ret (order : V ≃ Fin n) (F : List (Factor D R)) (x : ∀ v, D v) :
    (bucketElimM order F x).ret = bucketElim order F x := by
  have hbind : ∀ (m : TimeM ℕ (List (Factor D R))) (f : List (Factor D R) → TimeM ℕ R),
      (TimeM.bind m f).ret = (f m.ret).ret := fun m f => rfl
  unfold bucketElimM
  unfold bucketElim
  rw [hbind]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  rw [be_c_run_ret]

private theorem be_c_run_time_of_pairwise {W : Type*} {E : W → Type*} {S : Type*}
    [DecidableEq W] [∀ w, Fintype (E w)] [CommSemiring S] (order : W ≃ Fin n)
    (F : List (Factor E S)) (l : List (Fin n)) :
    l.Pairwise (· > ·) →
      (l.foldlM (fun P i => do
        ✓[stepCost (order.symm i) P]
        pure (eliminate (order.symm i) P)) F).time =
        (l.map fun i => stepCost (order.symm i)
          ((l.filter fun j => i < j).foldl (fun P j => eliminate (order.symm j) P)
            F)).sum := by
  induction l generalizing F with
  | nil =>
      intro _
      simp only [List.foldlM_nil, TimeM.time_pure, List.map_nil, List.sum_nil]
  | cons a l ih =>
      intro h
      rw [List.pairwise_cons] at h
      obtain ⟨hmem, hpair⟩ := h
      have hax : ∀ x ∈ a :: l, ¬ a < x := by
        intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact lt_irrefl _
        · exact not_lt_of_ge (le_of_lt (hmem x hx))
      have hfiltr : ((a :: l).filter fun j => a < j) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        exact fun hcon => hax x hx (of_decide_eq_true hcon)
      have hhead : stepCost (order.symm a)
          (((a :: l).filter fun j => a < j).foldl (fun P j => eliminate (order.symm j) P)
            F) = stepCost (order.symm a) F := by
        rw [hfiltr, List.foldl_nil]
      have hmap : (l.map fun i => stepCost (order.symm i)
            (((a :: l).filter fun j => i < j).foldl (fun P j => eliminate (order.symm j) P)
              F)) = l.map fun i => stepCost (order.symm i)
            ((l.filter fun j => i < j).foldl (fun P j => eliminate (order.symm j) P)
              (eliminate (order.symm a) F)) := by
        apply List.map_congr_left
        intro i hi
        have hia : decide (i < a) = true := decide_eq_true (hmem i hi)
        have hfc : ((a :: l).filter fun j => i < j)
            = a :: (l.filter fun j => i < j) := by
          simp [hia]
        rw [hfc, List.foldl_cons]
      simp only [List.foldlM_cons, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
        TimeM.ret_bind, TimeM.ret_pure, add_zero, List.map_cons, List.sum_cons]
      rw [ih _ hpair, hhead, hmap]

/-- **Operation count of bucket elimination.** For an ordering of the variables, a list $F$ of
factors and an assignment $x$, the cost of timed bucket elimination is the sum, over the variables
$v$, of the cost of the elimination step for $v$ on the factors pending just before $v$ is
eliminated, plus one unit fewer than the number of factors left at the end. -/
theorem bucketElimM_time [Fintype V] (order : V ≃ Fin n) (F : List (Factor D R))
    (x : ∀ v, D v) :
    (bucketElimM order F x).time =
      ∑ v, stepCost v (pendingAt order F v) +
        (((List.finRange n).reverse.foldl (fun P i => eliminate (order.symm i) P) F).length
          - 1) := by
  have hbind : ∀ (m : TimeM ℕ (List (Factor D R))) (f : List (Factor D R) → TimeM ℕ R),
      (TimeM.bind m f).time = m.time + (f m.ret).time := fun m f => rfl
  have hpairL : ((List.finRange n).reverse).Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_finRange n
  have hrun := be_c_run_time_of_pairwise order F ((List.finRange n).reverse) hpairL
  have hpend : ∀ i : Fin n, (((List.finRange n).reverse.filter fun j => i < j).foldl
      (fun P j => eliminate (order.symm j) P) F) = pendingAt order F (order.symm i) := by
    intro i
    unfold pendingAt
    rw [Equiv.apply_symm_apply]
  have hnodup : ((List.finRange n).reverse).Nodup :=
    List.nodup_reverse.mpr (List.nodup_finRange n)
  have hperm : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n).reverse := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnodup]
    intro a
    simp only [Finset.mem_toList, Finset.mem_univ, List.mem_reverse, List.mem_finRange]
  have hmap : (((List.finRange n).reverse.map fun i => stepCost (order.symm i)
      ((((List.finRange n).reverse.filter fun j => i < j).foldl
        (fun P j => eliminate (order.symm j) P) F))))
      = (List.finRange n).reverse.map fun i => stepCost (order.symm i)
        (pendingAt order F (order.symm i)) := by
    apply List.map_congr_left
    intro i _
    simp only [hpend]
  have hEq1 : (((List.finRange n).reverse.map fun i => stepCost (order.symm i)
      (pendingAt order F (order.symm i)))).sum
      = ∑ i : Fin n, stepCost (order.symm i) (pendingAt order F (order.symm i)) := by
    rw [← Finset.sum_map_toList]
    exact List.Perm.sum_eq (List.Perm.map _ hperm.symm)
  have hsum : (((List.finRange n).reverse.map fun i => stepCost (order.symm i)
      ((((List.finRange n).reverse.filter fun j => i < j).foldl
        (fun P j => eliminate (order.symm j) P) F)))).sum
      = ∑ v, stepCost v (pendingAt order F v) := by
    rw [hmap, hEq1]
    exact Equiv.sum_comp order.symm (fun v => stepCost v (pendingAt order F v))
  unfold bucketElimM
  rw [hbind]
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, be_c_run_ret]
  rw [hrun, hsum]

private theorem be_cd_prod_le_pow_card {α : Type*} (s : Finset α)
    (g : α → ℕ) (k : ℕ) (h : ∀ i ∈ s, g i ≤ k) :
    ∏ i ∈ s, g i ≤ k ^ s.card := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro _
      rw [Finset.prod_empty, Finset.card_empty, pow_zero]
  | insert a s ha ih =>
      intro h
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact Nat.mul_le_mul (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem be_cd_sum_le_sum {α : Type*} (s : Finset α)
    (f g : α → ℕ) (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro _
      rw [Finset.sum_empty, Finset.sum_empty]
  | insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact Nat.add_le_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem be_cd_filter_split {W : Type*} {E : W → Type*} {S : Type*}
    [DecidableEq W] (w : W) (Q : List (Factor E S)) :
    (Q.filter fun f => w ∉ f.scope).length + (Q.filter fun f => w ∈ f.scope).length =
      Q.length := by
  induction Q with
  | nil => simp only [List.filter_nil, List.length_nil, add_zero]
  | cons g t ih =>
      by_cases hg : w ∈ g.scope
      · have h1 : (g :: t).filter (fun f => w ∉ f.scope) =
            t.filter (fun f => w ∉ f.scope) := by simp [hg]
        have h2 : (g :: t).filter (fun f => w ∈ f.scope) =
            g :: t.filter (fun f => w ∈ f.scope) := by simp [hg]
        rw [h1, h2]
        simp only [List.length_cons]
        omega
      · have h1 : (g :: t).filter (fun f => w ∉ f.scope) =
            g :: t.filter (fun f => w ∉ f.scope) := by simp [hg]
        have h2 : (g :: t).filter (fun f => w ∈ f.scope) =
            t.filter (fun f => w ∈ f.scope) := by simp [hg]
        rw [h1, h2]
        simp only [List.length_cons]
        omega

private theorem be_cd_stepCost_le [Fintype V] (order : V ≃ Fin n) (F : List (Factor D R))
    (v : V) {k : ℕ} (hk : ∀ v, Fintype.card (D v) ≤ k) :
    stepCost v (pendingAt order F v) ≤
      k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) *
        ((bucket order F v).length + 1) := by
  have hstep : stepCost v (pendingAt order F v) =
      (∏ w ∈ (message v (bucket order F v)).scope, Fintype.card (D w)) *
        entryCost (Fintype.card (D v)) (bucket order F v).length := rfl
  rw [hstep]
  by_cases hk0 : k = 0
  · subst hk0
    have h0 := hk v
    have hd : Fintype.card (D v) = 0 := by omega
    have he0 : entryCost 0 (bucket order F v).length = 0 := by
      unfold entryCost
      omega
    rw [hd, he0, mul_zero]
    exact Nat.zero_le _
  · have hkpos : 0 < k := by omega
    have hj : (bucket order F v).length - 1 ≤ (bucket order F v).length :=
      Nat.sub_le _ _
    have h1 : Fintype.card (D v) * ((bucket order F v).length - 1) ≤
        Fintype.card (D v) * (bucket order F v).length :=
      Nat.mul_le_mul le_rfl hj
    have h2 : Fintype.card (D v) - 1 ≤ Fintype.card (D v) := Nat.sub_le _ _
    have h3 := Nat.add_le_add h1 h2
    have h4 : Fintype.card (D v) * ((bucket order F v).length + 1) =
        Fintype.card (D v) * (bucket order F v).length + Fintype.card (D v) := by
      rw [mul_add, mul_one]
    have hentry : entryCost (Fintype.card (D v)) (bucket order F v).length ≤
        Fintype.card (D v) * ((bucket order F v).length + 1) := by
      unfold entryCost
      omega
    have hmsg : (message v (bucket order F v)).scope =
        (((bucket order F v).map Factor.scope).foldr
          (fun s t : Finset V => s ∪ t) ∅).erase v := rfl
    have hnot : v ∉ (message v (bucket order F v)).scope := by
      rw [hmsg]
      exact Finset.notMem_erase v _
    have hprod : (∏ w ∈ (message v (bucket order F v)).scope, Fintype.card (D w)) *
        Fintype.card (D v) =
        ∏ w ∈ insert v (message v (bucket order F v)).scope, Fintype.card (D w) := by
      rw [Finset.prod_insert hnot]
      exact mul_comm _ _
    have hle1 : ∏ w ∈ insert v (message v (bucket order F v)).scope, Fintype.card (D w) ≤
        k ^ (insert v (message v (bucket order F v)).scope).card :=
      be_cd_prod_le_pow_card _ _ _ fun w _ => hk w
    have hcard := card_insert_message_scope_le order F v
    have hle2 : k ^ (insert v (message v (bucket order F v)).scope).card ≤
        k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) :=
      Nat.pow_le_pow_right hkpos hcard
    calc (∏ w ∈ (message v (bucket order F v)).scope, Fintype.card (D w)) *
            entryCost (Fintype.card (D v)) (bucket order F v).length
        ≤ (∏ w ∈ (message v (bucket order F v)).scope, Fintype.card (D w)) *
            (Fintype.card (D v) * ((bucket order F v).length + 1)) :=
          Nat.mul_le_mul le_rfl hentry
      _ = ((∏ w ∈ (message v (bucket order F v)).scope, Fintype.card (D w)) *
            Fintype.card (D v)) * ((bucket order F v).length + 1) := by
          rw [mul_assoc]
      _ = (∏ w ∈ insert v (message v (bucket order F v)).scope, Fintype.card (D w)) *
            ((bucket order F v).length + 1) := by rw [hprod]
      _ ≤ k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) *
            ((bucket order F v).length + 1) :=
          Nat.mul_le_mul (le_trans hle1 hle2) le_rfl

private theorem be_cd_count_run {W : Type*} {E : W → Type*} {S : Type*}
    [DecidableEq W] [∀ w, Fintype (E w)] [CommSemiring S] (order : W ≃ Fin n)
    (P : List (Factor E S)) (l : List (Fin n)) :
    l.Pairwise (· > ·) →
      (l.map fun i => (((l.filter fun j => i < j).foldl
        (fun P j => eliminate (order.symm j) P) P).filter
        fun f => order.symm i ∈ f.scope).length).sum +
      (l.foldl (fun P j => eliminate (order.symm j) P) P).length =
      P.length + l.length := by
  induction l generalizing P with
  | nil =>
      intro _
      simp only [List.map_nil, List.sum_nil, List.foldl_nil, List.length_nil]
      omega
  | cons a l ih =>
      intro h
      rw [List.pairwise_cons] at h
      obtain ⟨hmem, hpair⟩ := h
      have hax : ∀ x ∈ a :: l, ¬ a < x := by
        intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact lt_irrefl _
        · exact not_lt_of_ge (le_of_lt (hmem x hx))
      have hfiltr : ((a :: l).filter fun j => a < j) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        exact fun hcon => hax x hx (of_decide_eq_true hcon)
      have hhead : ((((a :: l).filter fun j => a < j).foldl
          (fun P j => eliminate (order.symm j) P) P).filter
          fun f => order.symm a ∈ f.scope).length =
          (P.filter fun f => order.symm a ∈ f.scope).length := by
        rw [hfiltr, List.foldl_nil]
      have hmap : (l.map fun i => ((((a :: l).filter fun j => i < j).foldl
          (fun P j => eliminate (order.symm j) P) P).filter
          fun f => order.symm i ∈ f.scope).length) =
          l.map fun i => (((l.filter fun j => i < j).foldl
            (fun P j => eliminate (order.symm j) P)
            (eliminate (order.symm a) P)).filter
            fun f => order.symm i ∈ f.scope).length := by
        apply List.map_congr_left
        intro i hi
        have hia : decide (i < a) = true := decide_eq_true (hmem i hi)
        have hfc : ((a :: l).filter fun j => i < j)
            = a :: (l.filter fun j => i < j) := by
          simp [hia]
        rw [hfc, List.foldl_cons]
      have hih := ih (eliminate (order.symm a) P) hpair
      have hlen := be_cd_filter_split (order.symm a) P
      have hel : (eliminate (order.symm a) P).length =
          (P.filter fun f => order.symm a ∉ f.scope).length + 1 := by
        have he : eliminate (order.symm a) P = P.filter
            (fun f => order.symm a ∉ f.scope) ++
            [message (order.symm a) (P.filter fun f => order.symm a ∈ f.scope)] := rfl
        have hsing : [message (order.symm a)
            (P.filter fun f => order.symm a ∈ f.scope)].length = 1 := rfl
        rw [he, List.length_append, hsing]
      simp only [List.map_cons, List.sum_cons, List.foldl_cons, List.length_cons]
      rw [hhead, hmap]
      omega

/-- **Bucket elimination uses $O((|F| + n) k^{w^* + 1})$ semiring operations.** Let $F$ be a list
of factors over $n$ variables whose domains have at most $k$ values each, and let $w^*$ be the
induced width of an ordering for the primal graph of $F$. For every assignment $x$, the cost of
timed bucket elimination along the ordering is at most
$(|F| + 2n) k^{w^* + 1} + (|F| + n)$. The simplified $O((|F| + n) k^{w^* + 1})$ reading is for
$1 \le k$; the displayed bound, with its additive term, is the general statement. Source: Dechter
(1999), Theorem 4 (p. 61), made precise under
the cost model of this file. -/
theorem bucketElimM_time_le [Fintype V] (order : V ≃ Fin n) (F : List (Factor D R))
    (x : ∀ v, D v) {k : ℕ} (hk : ∀ v, Fintype.card (D v) ≤ k) :
    (bucketElimM order F x).time ≤
      (F.length + 2 * n) * k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) +
        (F.length + n) := by
  rw [bucketElimM_time]
  have hpairL : ((List.finRange n).reverse).Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_finRange n
  have hpend : ∀ i : Fin n, (((List.finRange n).reverse.filter fun j => i < j).foldl
      (fun P j => eliminate (order.symm j) P) F) = pendingAt order F (order.symm i) := by
    intro i
    unfold pendingAt
    rw [Equiv.apply_symm_apply]
  have hnodup : ((List.finRange n).reverse).Nodup :=
    List.nodup_reverse.mpr (List.nodup_finRange n)
  have hperm : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n).reverse := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnodup]
    intro a
    simp only [Finset.mem_toList, Finset.mem_univ, List.mem_reverse, List.mem_finRange]
  have hcount := be_cd_count_run order F ((List.finRange n).reverse) hpairL
  have hmap : (((List.finRange n).reverse.map fun i => ((((List.finRange n).reverse.filter
        fun j => i < j).foldl (fun P j => eliminate (order.symm j) P) F).filter
        fun f => order.symm i ∈ f.scope).length))
      = (List.finRange n).reverse.map fun i => (bucket order F (order.symm i)).length := by
    apply List.map_congr_left
    intro i _
    simp only [hpend i, bucket]
  have hEq1 : (((List.finRange n).reverse.map
        fun i => (bucket order F (order.symm i)).length)).sum
      = ∑ i : Fin n, (bucket order F (order.symm i)).length := by
    rw [← Finset.sum_map_toList]
    exact List.Perm.sum_eq (List.Perm.map _ hperm.symm)
  have hsumB : (((List.finRange n).reverse.map fun i => ((((List.finRange n).reverse.filter
        fun j => i < j).foldl (fun P j => eliminate (order.symm j) P) F).filter
        fun f => order.symm i ∈ f.scope).length)).sum
      = ∑ v, (bucket order F v).length := by
    rw [hmap, hEq1]
    exact Equiv.sum_comp order.symm (fun v => (bucket order F v).length)
  have hlenL : ((List.finRange n).reverse).length = n := by
    rw [List.length_reverse, List.length_finRange]
  have hBlub : (∑ v, (bucket order F v).length) +
      (((List.finRange n).reverse.foldl (fun P i => eliminate (order.symm i) P) F).length) =
      F.length + n := by
    have hc := hcount
    rw [hsumB, hlenL] at hc
    exact hc
  have hsum : ∑ v, stepCost v (pendingAt order F v) ≤
      ∑ v, k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) *
        ((bucket order F v).length + 1) :=
    be_cd_sum_le_sum _ _ _ fun v _ => be_cd_stepCost_le order F v hk
  have hC : (∑ v, k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) *
        ((bucket order F v).length + 1)) =
      k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) *
        ((∑ v, (bucket order F v).length) + n) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr order, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hS1 : ∑ v, stepCost v (pendingAt order F v) ≤
      k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) *
        ((∑ v, (bucket order F v).length) + n) := by
    rw [← hC]
    exact hsum
  have hTlen : (((List.finRange n).reverse.foldl
      (fun P i => eliminate (order.symm i) P) F).length) - 1 ≤ F.length + n := by omega
  have hCmono : k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) *
      ((∑ v, (bucket order F v).length) + n) ≤
      (F.length + 2 * n) * k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) := by
    have h1 : (∑ v, (bucket order F v).length) + n ≤ F.length + 2 * n := by omega
    have h2 : k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) *
        ((∑ v, (bucket order F v).length) + n) ≤
        k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) * (F.length + 2 * n) :=
      Nat.mul_le_mul le_rfl h1
    have h3 : k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) * (F.length + 2 * n) =
        (F.length + 2 * n) * k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) :=
      mul_comm _ _
    omega
  exact Nat.add_le_add (le_trans hS1 hCmono) hTlen

private theorem be_ce_prod_le {α : Type*} (s : Finset α) (g : α → ℕ) (k : ℕ)
    (h : ∀ i ∈ s, g i ≤ k) : ∏ i ∈ s, g i ≤ k ^ s.card := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, le_refl]
  · intro a t hat ih h
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ,
      mul_comm (k ^ t.card) k]
    exact Nat.mul_le_mul (h a (Finset.mem_insert_self a t))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem be_ce_sum_le {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.sum_empty, le_refl]
  · intro a t hat ih h
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact Nat.add_le_add (h a (Finset.mem_insert_self a t))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem be_ce_input_scope_le {W : Type*} {E : W → Type*} {S : Type*} {m : ℕ}
    [Fintype W] (order : W ≃ Fin m) (F : List (Factor E S)) (f : Factor E S)
    (hf : f ∈ F) :
    f.scope.card ≤ SimpleGraph.inducedWidth order (primalGraph F) + 1 := by
  classical
  rcases Finset.eq_empty_or_nonempty f.scope with he | hne
  · rw [he, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨v, hvmem, hmax⟩ := Finset.exists_max_image f.scope order hne
    have hsub : f.scope.erase v ⊆ Finset.univ.filter fun u =>
        order u < order v ∧
          (SimpleGraph.inducedGraph order (primalGraph F)).Adj v u := by
      intro u hu
      rw [Finset.mem_filter]
      rw [Finset.mem_erase] at hu
      obtain ⟨huv, humem⟩ := hu
      refine ⟨Finset.mem_univ u, ?_, ?_⟩
      · exact lt_of_le_of_ne (hmax u humem) (fun heq => huv (order.injective heq))
      · have hprim : (primalGraph F).Adj u v := ⟨huv, f, hf, humem, hvmem⟩
        exact (SimpleGraph.le_inducedGraph order (primalGraph F) hprim).symm
    have h2c := Finset.card_le_card hsub
    have h3 : (Finset.univ.filter fun u => order u < order v ∧
        (SimpleGraph.inducedGraph order (primalGraph F)).Adj v u).card ≤
        SimpleGraph.inducedWidth order (primalGraph F) := by
      unfold SimpleGraph.inducedWidth
      exact Finset.le_sup (s := Finset.univ)
        (f := fun v => (Finset.univ.filter fun u => order u < order v ∧
          (SimpleGraph.inducedGraph order (primalGraph F)).Adj v u).card)
        (Finset.mem_univ v)
    have herase := Finset.card_erase_add_one hvmem
    omega

private theorem be_ce_list_sum_le (l : List ℕ) (c : ℕ)
    (h : ∀ x ∈ l, x ≤ c) : l.sum ≤ l.length * c := by
  revert h
  induction l with
  | nil =>
      intro _
      simp only [List.sum_nil, List.length_nil, zero_mul, le_refl]
  | cons a t ih =>
      intro h
      have ha : a ≤ c := h a (List.mem_cons.mpr (Or.inl rfl))
      have ht : t.sum ≤ t.length * c :=
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      rw [List.sum_cons, List.length_cons, add_mul, one_mul]
      have hle := Nat.add_le_add ha ht
      omega

/-- **Bucket elimination uses $O((|F| + n) k^{w^* + 1})$ table entries.** Let $F$ be a list of
factors over $n$ variables whose domains have at most $k \ge 1$ values each, and let $w^*$ be the
induced width of an ordering for the primal graph of $F$. Counting assignments to the declared
scopes of the factors of $F$ and of the messages of all buckets gives, in total, at most
$(|F| + n) k^{w^* + 1}$ entries; for well-scoped factors, these counts are their table entries. -/
theorem tableEntries_le [Fintype V] (order : V ≃ Fin n) (F : List (Factor D R)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : ∀ v, Fintype.card (D v) ≤ k) :
    (F.map fun f => ∏ w ∈ f.scope, Fintype.card (D w)).sum +
        ∑ v, ∏ w ∈ (message v (bucket order F v)).scope, Fintype.card (D w) ≤
      (F.length + n) * k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) := by
  have hinput : ∀ f ∈ F, ∏ w ∈ f.scope, Fintype.card (D w) ≤
      k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) := by
    intro f hf
    have h1 := be_ce_prod_le f.scope (fun w => Fintype.card (D w)) k
      (fun w _ => hk w)
    have h2 := be_ce_input_scope_le order F f hf
    exact le_trans h1 (Nat.pow_le_pow_right hk1 h2)
  have hmap : ∀ x ∈ F.map (fun f => ∏ w ∈ f.scope, Fintype.card (D w)),
      x ≤ k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨f, hf, rfl⟩ := hx
    exact hinput f hf
  have hsum1 := be_ce_list_sum_le _ _ hmap
  rw [List.length_map] at hsum1
  have hmsg : ∀ v : V, ∏ w ∈ (message v (bucket order F v)).scope,
      Fintype.card (D w) ≤ k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) := by
    intro v
    have h1 := be_ce_prod_le (message v (bucket order F v)).scope
      (fun w => Fintype.card (D w)) k (fun w _ => hk w)
    have h2 := card_message_scope_le order F v
    have h3 := Nat.pow_le_pow_right hk1 h2
    have h4 : k ^ SimpleGraph.inducedWidth order (primalGraph F) ≤
        k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) :=
      Nat.pow_le_pow_right hk1 (Nat.le_succ _)
    exact le_trans (le_trans h1 h3) h4
  have hsum2 : (∑ v, ∏ w ∈ (message v (bucket order F v)).scope,
      Fintype.card (D w)) ≤
      n * k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) := by
    have hle : (∑ v, ∏ w ∈ (message v (bucket order F v)).scope,
        Fintype.card (D w)) ≤
        ∑ _ : V, k ^ (SimpleGraph.inducedWidth order (primalGraph F) + 1) :=
      be_ce_sum_le _ _ _ (fun v _ => hmsg v)
    have hcard : Fintype.card V = n := by
      rw [Fintype.card_congr order, Fintype.card_fin]
    rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hle
    exact hle
  have hfin := Nat.add_le_add hsum1 hsum2
  rw [add_mul]
  exact hfin

private theorem be_c_prodM_ret {S : Type*} [CommSemiring S] (l : List S) :
    (prodM l).ret = l.prod := by
  induction l with
  | nil => simp only [prodM, TimeM.ret_pure, List.prod_nil]
  | cons a t ih =>
      cases t with
      | nil => simp only [prodM, TimeM.ret_pure, List.prod_cons, List.prod_nil, mul_one]
      | cons b l => simp only [prodM, TimeM.ret_bind, TimeM.ret_pure, ih,
          List.prod_cons]

private theorem be_c_prodM_time {S : Type*} [CommSemiring S] (l : List S) :
    (prodM l).time = l.length - 1 := by
  induction l with
  | nil => simp [prodM]
  | cons a t ih =>
      cases t with
      | nil => simp [prodM]
      | cons b l =>
          simp only [prodM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih,
            List.length_cons]
          omega

private theorem be_c_entryM_ret_list {W : Type*} {E : W → Type*} {S : Type*}
    [DecidableEq W] [CommSemiring S] (v : W) (B : List (Factor E S))
    (x : ∀ w, E w) (as : List (E v)) :
    (entryM v B x as).ret =
      (as.map fun a => (B.map fun f => f.fn (Function.update x v a)).prod).sum := by
  induction as with
  | nil => simp only [entryM, TimeM.ret_pure, List.map_nil, List.sum_nil]
  | cons a t ih =>
      cases t with
      | nil =>
          simp only [entryM, be_c_prodM_ret, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
      | cons b l =>
          simp only [entryM, TimeM.ret_bind, TimeM.ret_pure, be_c_prodM_ret, ih,
            List.map_cons, List.sum_cons]

private theorem be_c_entryM_time_list {W : Type*} {E : W → Type*} {S : Type*}
    [DecidableEq W] [CommSemiring S] (v : W) (B : List (Factor E S))
    (x : ∀ w, E w) (as : List (E v)) :
    (entryM v B x as).time = as.length * (B.length - 1) + (as.length - 1) := by
  induction as with
  | nil => simp [entryM]
  | cons a t ih =>
      cases t with
      | nil =>
          have h1 : ([a].length) = 1 := rfl
          simp only [entryM, be_c_prodM_time, List.length_map, h1]
          omega
      | cons b l =>
          simp only [entryM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
            be_c_prodM_time, List.length_map, ih]
          have hlen : (a :: b :: l).length = (b :: l).length + 1 := rfl
          have hpos : (b :: l).length = List.length l + 1 := rfl
          have hmul : (a :: b :: l).length * (B.length - 1)
              = (b :: l).length * (B.length - 1) + (B.length - 1) := by
            rw [hlen, add_mul, one_mul]
          rw [hmul]
          omega

/-- **The timed entry computes the message entry.** For a variable $v$, a list $B$ of factors and
an assignment $x$, the timed message entry over all the values of $v$ returns the value at $x$ of
the message of $B$ for $v$. -/
theorem entryM_ret (v : V) (B : List (Factor D R)) (x : ∀ w, D w) :
    (entryM v B x (univ : Finset (D v)).toList).ret = (message v B).fn x := by
  have hmsg : (message v B).fn x
      = ∑ a : D v, (B.map fun f => f.fn (Function.update x v a)).prod := rfl
  rw [be_c_entryM_ret_list, hmsg, Finset.sum_map_toList]

/-- **The timed entry costs what the cost model charges.** For a variable $v$ with $d$ values, a
list $B$ of $j$ factors and an assignment $x$, the timed message entry over all the values of $v$
costs $d (j - 1) + (d - 1)$, the cost of a message entry. -/
theorem entryM_time (v : V) (B : List (Factor D R)) (x : ∀ w, D w) :
    (entryM v B x (univ : Finset (D v)).toList).time =
      entryCost (Fintype.card (D v)) B.length := by
  rw [be_c_entryM_time_list]
  unfold entryCost
  simp only [Finset.length_toList, Finset.card_univ]

end Cslib.MachineLearning.GraphicalModels.BucketElimination

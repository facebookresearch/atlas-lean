/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CSP.ConstraintWidth
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-!
# Strong k-consistency and Freuder's backtrack-free search theorem

A *partial solution* of a binary CSP (`BinaryCSP X D`, from AC-3) within domains
`dom : X → Finset D` is a partial assignment `τ : X → Option D` whose assigned values lie in
their domains and satisfy every arc between assigned variables (`IsPartialSolution`); a self-arc
`(x, x)` is a unary constraint on `x`. The CSP is *`k`-consistent* when every partial solution
on a set of `k - 1` variables extends to any further variable (`KConsistent`), and *strongly
`k`-consistent* when it is `j`-consistent for every `j ≤ k` (`StronglyKConsistent`). An ordering
of the variables is *backtrack-free* when, at each variable, every partial solution on the
earlier variables extends to it (`BacktrackFree`): backtracking search along the ordering
never has to undo a choice, whatever order it tries the values in.

Main results:

* `kConsistent_one_iff`: 1-consistency means that every variable has a value of its domain
  allowed by its self-arcs.
* `KConsistent.arcConsistent`: in node consistent domains, 2-consistency makes every listed arc
  consistent.
* `stronglyKConsistent_two_iff`, `arcConsistent_iff_stronglyKConsistent_two`: for symmetric
  constraints listed in both orientations and node consistent domains (`NodeConsistent`), strong
  2-consistency is arc consistency of every arc together with nonempty domains.
* `exists_extend_of_kConsistent`: at a variable with `w` earlier neighbors in the constraint
  graph, `(w + 1)`-consistency extends every partial solution on the earlier variables.
* `backtrackFree_of_stronglyKConsistent` (**Freuder**): for a strongly `k`-consistent CSP, every
  ordering of width less than `k` is backtrack-free; `exists_backtrackFree_of_stronglyKConsistent`:
  some ordering is, when the ordinary width is less than `k`.
* `BacktrackFree.exists_isSolution_extend`, `BacktrackFree.exists_isSolution`,
  `exists_isSolution_of_stronglyKConsistent`: along a backtrack-free ordering every partial
  solution on an initial segment extends to a solution; in particular a solution exists.

## Scope

Only the properties are formalized: no algorithm that achieves `k`-consistency, and no cost.

Sources: E. C. Freuder, *A sufficient condition for backtrack-free search*, J. ACM 29 (1982),
24–32, Section 2 and Theorem 1 (pp. 26–27); V. Kumar, *Algorithms for constraint-satisfaction
problems: a survey*, AI Magazine 13(1) (1992), 32–44, pp. 33–37.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.ArcConsistency

/-- **Partial solution.** Let $P$ be a binary CSP with variables $X$ and values $D$, and give
each variable $x$ a finite domain $\mathrm{dom}(x) \subseteq D$. A partial assignment
$\tau : X \to \mathrm{Option}\ D$ assigns $x$ the value $a$ when $\tau(x) = \mathrm{some}\ a$ and
leaves $x$ unassigned when $\tau(x) = \mathrm{none}$. It is a partial solution of $P$ within
$\mathrm{dom}$ when every assigned value lies in the domain of its variable and every arc
$(x, y)$ of $P$ whose endpoints are both assigned allows their values; a self-arc $(x, x)$ is a
unary constraint on $x$. -/
def IsPartialSolution {X D : Type*} (P : BinaryCSP X D) (dom : X → Finset D)
    (τ : X → Option D) : Prop :=
  (∀ x, ∀ a ∈ τ x, a ∈ dom x) ∧
    ∀ e ∈ P.arcs, ∀ a ∈ τ e.1, ∀ b ∈ τ e.2, P.allowed e.1 e.2 a b = true

/-- **k-consistency.** A binary CSP $P$ is $k$-consistent within domains $\mathrm{dom}$ when,
for every set $S$ of $k - 1$ variables and every partial solution $\tau$ of $P$ within
$\mathrm{dom}$ that assigns exactly the variables of $S$, every variable $y \notin S$ has a value
$b \in \mathrm{dom}(y)$ such that $\tau$ together with $y = b$ is again a partial solution.
Every binary CSP is $0$-consistent, vacuously. -/
def KConsistent {X D : Type*} [DecidableEq X] (P : BinaryCSP X D) (dom : X → Finset D)
    (k : ℕ) : Prop :=
  ∀ (S : Finset X) (τ : X → Option D), S.card + 1 = k → (∀ x, (τ x).isSome ↔ x ∈ S) →
    IsPartialSolution P dom τ → ∀ y ∉ S,
      ∃ b ∈ dom y, IsPartialSolution P dom (Function.update τ y (some b))

/-- **Strong k-consistency.** A binary CSP $P$ is strongly $k$-consistent within domains
$\mathrm{dom}$ when it is $j$-consistent within $\mathrm{dom}$ for every $j \le k$. -/
def StronglyKConsistent {X D : Type*} [DecidableEq X] (P : BinaryCSP X D) (dom : X → Finset D)
    (k : ℕ) : Prop :=
  ∀ j ≤ k, KConsistent P dom j

/-- **Node consistency.** Domains $\mathrm{dom}$ are node consistent for a binary CSP $P$ when
every value $a \in \mathrm{dom}(x)$ of every variable $x$ is allowed by every self-arc $(x, x)$ of
$P$, that is, satisfies the unary constraints on $x$. -/
def NodeConsistent {X D : Type*} (P : BinaryCSP X D) (dom : X → Finset D) : Prop :=
  ∀ x, ∀ a ∈ dom x, (x, x) ∈ P.arcs → P.allowed x x a a = true

/-- **Backtrack-free ordering.** Let $P$ be a binary CSP with finitely many variables and let
$d$ be an ordering of its variables, a bijection onto the positions $\{0, \ldots, |X| - 1\}$.
The ordering $d$ is backtrack-free within domains $\mathrm{dom}$ when, for every variable $y$,
every partial solution of $P$ within $\mathrm{dom}$ that assigns exactly the variables placed
before $y$ extends to a partial solution that also assigns $y$ a value of $\mathrm{dom}(y)$. -/
def BacktrackFree {X D : Type*} [DecidableEq X] [Fintype X] (P : BinaryCSP X D)
    (dom : X → Finset D) (d : X ≃ Fin (Fintype.card X)) : Prop :=
  ∀ (y : X) (τ : X → Option D), (∀ x, (τ x).isSome ↔ d x < d y) →
    IsPartialSolution P dom τ →
      ∃ b ∈ dom y, IsPartialSolution P dom (Function.update τ y (some b))

/-- Being a partial solution is decidable for finitely many variables. -/
instance decidableIsPartialSolution {X D : Type*} [Fintype X] [DecidableEq X] [DecidableEq D]
    (P : BinaryCSP X D) (dom : X → Finset D) (τ : X → Option D) :
    Decidable (IsPartialSolution P dom τ) :=
  inferInstanceAs (Decidable ((∀ x, ∀ a ∈ τ x, a ∈ dom x) ∧
    ∀ e ∈ P.arcs, ∀ a ∈ τ e.1, ∀ b ∈ τ e.2, P.allowed e.1 e.2 a b = true))

/-- `k`-consistency is decidable for finitely many variables and values. -/
instance decidableKConsistent {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D]
    [DecidableEq D] (P : BinaryCSP X D) (dom : X → Finset D) (k : ℕ) :
    Decidable (KConsistent P dom k) :=
  @Fintype.decidableForallFintype (Finset X) _
    (fun _ => @Fintype.decidableForallFintype (X → Option D) _ (fun _ => inferInstance) _) _

/-- Strong `k`-consistency is decidable for finitely many variables and values. -/
instance decidableStronglyKConsistent {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D]
    [DecidableEq D] (P : BinaryCSP X D) (dom : X → Finset D) (k : ℕ) :
    Decidable (StronglyKConsistent P dom k) :=
  inferInstanceAs (Decidable (∀ j ≤ k, KConsistent P dom j))

/-- Node consistency is decidable for finitely many variables. -/
instance decidableNodeConsistent {X D : Type*} [Fintype X] [DecidableEq X] (P : BinaryCSP X D)
    (dom : X → Finset D) : Decidable (NodeConsistent P dom) :=
  inferInstanceAs (Decidable (∀ x, ∀ a ∈ dom x, (x, x) ∈ P.arcs → P.allowed x x a a = true))

/-- Backtrack-freeness of an ordering is decidable for finitely many variables and values. -/
instance decidableBacktrackFree {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D]
    [DecidableEq D] (P : BinaryCSP X D) (dom : X → Finset D) (d : X ≃ Fin (Fintype.card X)) :
    Decidable (BacktrackFree P dom d) :=
  @Fintype.decidableForallFintype X _
    (fun _ => @Fintype.decidableForallFintype (X → Option D) _ (fun _ => inferInstance) _) _

/-- **Extending a partial solution at an unassigned variable.** Let $\tau$ be a partial solution
of a binary CSP $P$ within domains $\mathrm{dom}$ that leaves $y$ unassigned. Then $\tau$
together with $y = b$ is a partial solution exactly when $b \in \mathrm{dom}(y)$, every self-arc
$(y, y)$ allows $(b, b)$, and every arc between $y$ and an assigned variable $z$ with
$\tau(z) = \mathrm{some}\ c$ allows $y = b$ together with $z = c$, in either orientation. -/
theorem isPartialSolution_update_iff {X D : Type*} [DecidableEq X] {P : BinaryCSP X D}
    {dom : X → Finset D} {τ : X → Option D} (hτ : IsPartialSolution P dom τ) {y : X}
    (hy : τ y = none) {b : D} :
    IsPartialSolution P dom (Function.update τ y (some b)) ↔
      b ∈ dom y ∧ ((y, y) ∈ P.arcs → P.allowed y y b b = true) ∧
        ∀ z, ∀ c ∈ τ z, ((y, z) ∈ P.arcs → P.allowed y z b c = true) ∧
          ((z, y) ∈ P.arcs → P.allowed z y c b = true) := by
  constructor
  · intro h
    obtain ⟨hmem, harc⟩ := h
    have hby : Function.update τ y (some b) y = some b :=
      Function.update_self y (some b) τ
    have hbym : b ∈ Function.update τ y (some b) y := Option.mem_def.mp hby
    refine ⟨hmem y b hbym, ?_, ?_⟩
    · intro hyy
      exact harc (y, y) hyy b hbym b hbym
    · intro z c hcz
      by_cases hzy : z = y
      · rw [hzy, hy] at hcz
        exact absurd hcz (Option.not_mem_none c)
      · have hzz : Function.update τ y (some b) z = τ z :=
          Function.update_of_ne hzy (some b) τ
        have hcz' : c ∈ Function.update τ y (some b) z := by
          rw [hzz]
          exact hcz
        refine ⟨?_, ?_⟩
        · intro hyz
          exact harc (y, z) hyz b hbym c hcz'
        · intro hzy'
          exact harc (z, y) hzy' c hcz' b hbym
  · intro h
    obtain ⟨hby, hloop, hcomp⟩ := h
    obtain ⟨hmem0, harc0⟩ := hτ
    refine ⟨?_, ?_⟩
    · intro x a hax
      by_cases hxy : x = y
      · rw [hxy, Function.update_self, Option.mem_some_iff] at hax
        rw [hxy, ← hax]
        exact hby
      · rw [Function.update_of_ne hxy] at hax
        exact hmem0 x a hax
    · intro e he a' ha c' hc
      by_cases h1 : e.1 = y
      · by_cases h2 : e.2 = y
        · rw [h1, Function.update_self] at ha
          rw [h2, Function.update_self] at hc
          rw [Option.mem_some_iff] at ha hc
          rw [h1, h2, ← ha, ← hc]
          apply hloop
          have hee : (e.1, e.2) = (y, y) := by rw [h1, h2]
          rw [← hee, Prod.mk.eta]
          exact he
        · rw [h1, Function.update_self] at ha
          rw [Function.update_of_ne h2] at hc
          rw [Option.mem_some_iff] at ha
          rw [h1, ← ha]
          apply (hcomp e.2 c' hc).1
          have hee : (e.1, e.2) = (y, e.2) := by rw [h1]
          rw [← hee, Prod.mk.eta]
          exact he
      · by_cases h2 : e.2 = y
        · rw [Function.update_of_ne h1] at ha
          rw [h2, Function.update_self] at hc
          rw [Option.mem_some_iff] at hc
          rw [h2, ← hc]
          apply (hcomp e.1 a' ha).2
          have hee : (e.1, e.2) = (e.1, y) := by rw [h2]
          rw [← hee, Prod.mk.eta]
          exact he
        · rw [Function.update_of_ne h1] at ha
          rw [Function.update_of_ne h2] at hc
          exact harc0 e he a' ha c' hc

private theorem sc_a_empty_partial {X D : Type*} (P : BinaryCSP X D)
    (dom : X → Finset D) :
    IsPartialSolution P dom (fun _ => none) := by
  refine ⟨?_, ?_⟩
  · intro x a hax
    exact absurd hax (Option.not_mem_none a)
  · intro e _ a hax
    exact absurd hax (Option.not_mem_none a)

/-- **1-consistency.** A binary CSP $P$ is $1$-consistent within domains $\mathrm{dom}$ exactly
when every variable $y$ has a value $b \in \mathrm{dom}(y)$ allowed by every self-arc
$(y, y)$ of $P$. In particular $1$-consistency requires every domain to be nonempty. -/
theorem kConsistent_one_iff {X D : Type*} [DecidableEq X] {P : BinaryCSP X D}
    {dom : X → Finset D} :
    KConsistent P dom 1 ↔ ∀ y, ∃ b ∈ dom y, (y, y) ∈ P.arcs → P.allowed y y b b = true := by
  constructor
  · intro hK y
    have hempty : IsPartialSolution P dom (fun _ => none) := sc_a_empty_partial P dom
    have hcard : (∅ : Finset X).card + 1 = 1 := by rw [Finset.card_empty]
    have hsupp : ∀ x, ((fun _ => (none : Option D)) x).isSome ↔ x ∈ (∅ : Finset X) := by
      intro x
      exact iff_of_false (by simp) (Finset.notMem_empty x)
    have hy0 : (fun _ => (none : Option D)) y = none := rfl
    obtain ⟨b, hb, hpb⟩ :=
      hK ∅ (fun _ => (none : Option D)) hcard hsupp hempty y (Finset.notMem_empty y)
    have hloop := ((isPartialSolution_update_iff hempty hy0).mp hpb).2.1
    exact ⟨b, hb, hloop⟩
  · intro hRHS S τ hcard hsupp hτ y _
    have hcard0 : S.card = 0 := by omega
    have hSE : S = ∅ := Finset.card_eq_zero.mp hcard0
    subst hSE
    have hnone : ∀ w, τ w = none := by
      intro w
      have hns : ¬(τ w).isSome := by
        intro his
        exact Finset.notMem_empty w ((hsupp w).mp his)
      exact Option.not_isSome_iff_eq_none.mp hns
    obtain ⟨b, hb, hloop⟩ := hRHS y
    refine ⟨b, hb, ?_⟩
    refine (isPartialSolution_update_iff hτ (hnone y)).mpr ?_
    refine ⟨hb, hloop, ?_⟩
    intro z c hcz
    rw [hnone z] at hcz
    exact absurd hcz (Option.not_mem_none c)

private theorem sc_a_supp_none {X D : Type*} {S : Finset X} {τ : X → Option D}
    (hsupp : ∀ x, (τ x).isSome ↔ x ∈ S) {z : X} (hz : z ∉ S) : τ z = none := by
  have hns : ¬(τ z).isSome := fun his => hz ((hsupp z).mp his)
  exact Option.not_isSome_iff_eq_none.mp hns

private theorem sc_a_singleton_partial {X D : Type*} [DecidableEq X] {P : BinaryCSP X D}
    {dom : X → Finset D} (hnode : NodeConsistent P dom) {x : X} {a : D}
    (ha : a ∈ dom x) :
    IsPartialSolution P dom (Function.update (fun _ => none) x (some a)) := by
  have hempty : IsPartialSolution P dom (fun _ => none) := sc_a_empty_partial P dom
  have hx : (fun _ => (none : Option D)) x = none := rfl
  refine (isPartialSolution_update_iff hempty hx).mpr ?_
  refine ⟨ha, ?_, ?_⟩
  · intro hxx
    exact hnode x a ha hxx
  · intro z c hcz
    exact absurd hcz (Option.not_mem_none c)

/-- **Arc consistency from $2$-consistency in node-consistent domains.** Let $P$ be a binary CSP
with decidable equality on its variables, and let the finite domains $\mathrm{dom}$ be node
consistent. If $P$ is $2$-consistent within $\mathrm{dom}$, then every listed arc $(x, y)$ of $P$ is
consistent: each $a \in \mathrm{dom}(x)$ has some $b \in \mathrm{dom}(y)$ such that the arc allows
$x = a$ together with $y = b$. This includes self-arcs, and it needs neither symmetric constraints
nor listed reverse arcs.

Source: derived here. -/
theorem KConsistent.arcConsistent {X D : Type*} [DecidableEq X] {P : BinaryCSP X D}
    {dom : X → Finset D} (hK2 : KConsistent P dom 2) (hnode : NodeConsistent P dom) :
    ∀ e ∈ P.arcs, ArcConsistent P dom e := by
  intro e he a ha
  by_cases hloop : e.1 = e.2
  · have hee : (e.1, e.1) ∈ P.arcs := by
      have h2 : (e.1, e.2) = (e.1, e.1) := by rw [hloop]
      rw [← h2, Prod.mk.eta]
      exact he
    have hallow : P.allowed e.1 e.1 a a = true := hnode e.1 a ha hee
    rw [← hloop]
    exact ⟨a, ha, hallow⟩
  · have hne12 : e.1 ≠ e.2 := hloop
    have hcard : ({e.1} : Finset X).card + 1 = 2 := by rw [Finset.card_singleton]
    have hsupp : ∀ x, (Function.update (fun _ => none) e.1 (some a) x).isSome ↔
        x ∈ ({e.1} : Finset X) := by
      intro x
      rw [Function.pred_update (fun ⦃_⦄ (o : Option D) => o.isSome = true)]
      simp
    have hsing : IsPartialSolution P dom
        (Function.update (fun _ => none) e.1 (some a)) :=
      sc_a_singleton_partial hnode ha
    have h2mem : e.2 ∉ ({e.1} : Finset X) := by
      simp only [Finset.mem_singleton]
      exact Ne.symm hne12
    obtain ⟨b, hb, hpb⟩ := hK2 {e.1} _ hcard hsupp hsing e.2 h2mem
    have hy2 : Function.update (fun _ => none) e.1 (some a) e.2 = none :=
      Function.update_of_ne (Ne.symm hne12) (some a) (fun _ => none)
    have hcomp := ((isPartialSolution_update_iff hsing hy2).mp hpb).2.2
    have ha1 : a ∈ Function.update (fun _ => none) e.1 (some a) e.1 :=
      Option.mem_def.mp (Function.update_self e.1 (some a) (fun _ => none))
    have he12 : (e.1, e.2) ∈ P.arcs := by
      rw [Prod.mk.eta]
      exact he
    exact ⟨b, hb, (hcomp e.1 a ha1).2 he12⟩

/-- **Arc consistency and strong 2-consistency.** Let $P$ be a binary CSP whose constraints are
symmetric and whose arcs are listed in both orientations, and let the domains $\mathrm{dom}$ be
node consistent. Then $P$ is strongly $2$-consistent within $\mathrm{dom}$ exactly when every
domain is nonempty and every arc of $P$ is consistent. -/
theorem stronglyKConsistent_two_iff {X D : Type*} [DecidableEq X] {P : BinaryCSP X D}
    {dom : X → Finset D} (hsym : Symmetric P) (hrev : ∀ e ∈ P.arcs, e.swap ∈ P.arcs)
    (hnode : NodeConsistent P dom) :
    StronglyKConsistent P dom 2 ↔
      (∀ x, (dom x).Nonempty) ∧ ∀ e ∈ P.arcs, ArcConsistent P dom e := by
  constructor
  · intro hS
    have hK1 : KConsistent P dom 1 := hS 1 (by omega)
    have hK2 : KConsistent P dom 2 := hS 2 (by omega)
    refine ⟨?_, ?_⟩
    · intro x
      obtain ⟨b, hb, -⟩ := (kConsistent_one_iff.mp hK1) x
      exact ⟨b, hb⟩
    · exact hK2.arcConsistent hnode
  · intro hBack j hj
    obtain ⟨hne, hac⟩ := hBack
    have hj02 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj02 with rfl | rfl | rfl
    · intro S τ hcard _ _ _ _
      exfalso
      omega
    · rw [kConsistent_one_iff]
      intro y
      obtain ⟨a, ha⟩ := hne y
      exact ⟨a, ha, hnode y a ha⟩
    · intro S τ hcard hsupp hτ y hyS
      have hcard1 : S.card = 1 := by omega
      obtain ⟨x0, hxS⟩ := Finset.card_eq_one.mp hcard1
      subst hxS
      have hy : τ y = none := sc_a_supp_none hsupp hyS
      have hxsupp : (τ x0).isSome := (hsupp x0).mpr (Finset.mem_singleton_self x0)
      obtain ⟨a, hxa⟩ := Option.isSome_iff_exists.mp hxsupp
      have hax : a ∈ dom x0 := hτ.1 x0 a (Option.mem_def.mp hxa)
      have hex : ∃ b ∈ dom y, (((y, x0) ∈ P.arcs → P.allowed y x0 b a = true) ∧
          ((x0, y) ∈ P.arcs → P.allowed x0 y a b = true)) := by
        by_cases hxy : (x0, y) ∈ P.arcs ∨ (y, x0) ∈ P.arcs
        · have hxy' : (x0, y) ∈ P.arcs := by
            rcases hxy with h | h
            · exact h
            · exact hrev (y, x0) h
          have hacx0y := hac (x0, y) hxy'
          obtain ⟨b, hb, hab⟩ := hacx0y a hax
          have hcompat : ((y, x0) ∈ P.arcs → P.allowed y x0 b a = true) ∧
              ((x0, y) ∈ P.arcs → P.allowed x0 y a b = true) := by
            refine ⟨?_, ?_⟩
            · intro _
              have hsymm := hsym x0 y a b
              rw [← hsymm]
              exact hab
            · intro _
              exact hab
          exact ⟨b, hb, hcompat⟩
        · have h1 : (y, x0) ∉ P.arcs := fun h => hxy (Or.inr h)
          have h2 : (x0, y) ∉ P.arcs := fun h => hxy (Or.inl h)
          obtain ⟨b, hb⟩ := hne y
          have hcompat : ((y, x0) ∈ P.arcs → P.allowed y x0 b a = true) ∧
              ((x0, y) ∈ P.arcs → P.allowed x0 y a b = true) := by
            refine ⟨?_, ?_⟩
            · intro hcon
              exact absurd hcon h1
            · intro hcon
              exact absurd hcon h2
          exact ⟨b, hb, hcompat⟩
      obtain ⟨b, hb, hcompat⟩ := hex
      refine ⟨b, hb, (isPartialSolution_update_iff hτ hy).mpr ⟨hb, ?_, ?_⟩⟩
      · intro hyy
        exact hnode y b hb hyy
      · intro z c hcz
        by_cases hzx : z = x0
        · rw [hzx] at hcz ⊢
          rw [hxa, Option.mem_some_iff] at hcz
          rw [← hcz]
          exact hcompat
        · have hzx' : z ∉ ({x0} : Finset X) := by
            simp only [Finset.mem_singleton]
            exact hzx
          have hz : τ z = none := sc_a_supp_none hsupp hzx'
          rw [hz] at hcz
          exact absurd hcz (Option.not_mem_none c)

/-- **Characterizing strong 2-consistency in nonempty, node-consistent domains.** Let $P$ be
a binary CSP whose constraints are symmetric and whose arcs are listed in both orientations,
and let the domains $\mathrm{dom}$ be nonempty and node consistent. Then every arc of $P$ is
consistent exactly when $P$ is strongly $2$-consistent within $\mathrm{dom}$. -/
theorem arcConsistent_iff_stronglyKConsistent_two {X D : Type*} [DecidableEq X]
    {P : BinaryCSP X D} {dom : X → Finset D} (hsym : Symmetric P)
    (hrev : ∀ e ∈ P.arcs, e.swap ∈ P.arcs) (hnode : NodeConsistent P dom)
    (hne : ∀ x, (dom x).Nonempty) :
    (∀ e ∈ P.arcs, ArcConsistent P dom e) ↔ StronglyKConsistent P dom 2 := by
  rw [stronglyKConsistent_two_iff hsym hrev hnode]
  exact ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩

/-- **The extension step.** Let $P$ be a binary CSP with finitely many variables, $d$ an
ordering of its variables and $y$ a variable with $w$ neighbors in the simple constraint graph
placed before $y$. If $P$ is $(w + 1)$-consistent within domains $\mathrm{dom}$, then every
partial solution of $P$ within $\mathrm{dom}$ that assigns exactly the variables placed before
$y$ extends to a partial solution that also assigns $y$ a value of $\mathrm{dom}(y)$. -/
theorem exists_extend_of_kConsistent {X D : Type*} [DecidableEq X] [Fintype X] {P : BinaryCSP X D}
    {dom : X → Finset D} {d : X ≃ Fin (Fintype.card X)} {y : X}
    (hk : KConsistent P dom (P.vertexWidth d y + 1))
    {τ : X → Option D} (hsupp : ∀ x, (τ x).isSome ↔ d x < d y)
    (hτ : IsPartialSolution P dom τ) :
    ∃ b ∈ dom y, IsPartialSolution P dom (Function.update τ y (some b)) := by
  set S : Finset X :=
    Finset.univ.filter fun z => P.constraintGraph.Adj y z ∧ d z < d y
  set τ' : X → Option D := fun x => if x ∈ S then τ x else none with hτ'
  have hcard : S.card + 1 = P.vertexWidth d y + 1 := rfl
  have hyS : y ∉ S := by
    intro hmem
    exact lt_irrefl _ (Finset.mem_filter.mp hmem).2.2
  have hsupp' : ∀ x, (τ' x).isSome ↔ x ∈ S := by
    intro x
    by_cases hx : x ∈ S
    · simp [hτ', hx, hsupp, (Finset.mem_filter.mp hx).2.2]
    · simp [hτ', hx]
  have hτ'part : IsPartialSolution P dom τ' := by
    constructor
    · intro x a ha
      by_cases hx : x ∈ S
      · simp [hτ', hx] at ha
        exact hτ.1 x a ha
      · simp [hτ', hx] at ha
    · intro e he a ha b hb
      have h1 : e.1 ∈ S := by
        by_contra hcon
        simp [hτ', hcon] at ha
      have h2 : e.2 ∈ S := by
        by_contra hcon
        simp [hτ', hcon] at hb
      simp [hτ', h1, h2] at ha hb
      exact hτ.2 e he a ha b hb
  obtain ⟨b, hbdom, hbτ'⟩ := hk S τ' hcard hsupp' hτ'part y hyS
  have hyτ : τ y = none := by
    cases h : τ y with
    | none => rfl
    | some a =>
      have hsome : (τ y).isSome := by simp [h]
      exact absurd ((hsupp y).mp hsome) (lt_irrefl _)
  have hyτ' : τ' y = none := by simp [hτ', hyS]
  rw [isPartialSolution_update_iff hτ'part hyτ'] at hbτ'
  obtain ⟨-, hloop, hlinks⟩ := hbτ'
  refine ⟨b, hbdom, ?_⟩
  rw [isPartialSolution_update_iff hτ hyτ]
  refine ⟨hbdom, hloop, ?_⟩
  intro z c hcz
  have hzy : z ≠ y := by
    intro hcon
    subst hcon
    simp [hyτ] at hcz
  have hlt : d z < d y := by
    have hsome : (τ z).isSome := by
      cases h : τ z with
      | none => simp [h] at hcz
      | some _ => simp
    exact (hsupp z).mp hsome
  constructor
  · intro hyz
    have hadj : P.constraintGraph.Adj y z := ⟨Ne.symm hzy, Or.inl hyz⟩
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hadj, hlt⟩
    have hcz' : c ∈ τ' z := by simp [hτ', hzS, hcz]
    exact (hlinks z c hcz').1 hyz
  · intro hzy'
    have hadj : P.constraintGraph.Adj y z := ⟨Ne.symm hzy, Or.inr hzy'⟩
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hadj, hlt⟩
    have hcz' : c ∈ τ' z := by simp [hτ', hzS, hcz]
    exact (hlinks z c hcz').2 hzy'

/-- **Strong consistency above the width makes an ordering backtrack-free** (Freuder, Theorem 1
(1)). Let $P$ be a binary CSP with finitely many variables and $d$ an ordering of its variables
of width less than $k$. If $P$ is strongly $k$-consistent within domains $\mathrm{dom}$, then $d$
is backtrack-free within $\mathrm{dom}$. -/
theorem backtrackFree_of_stronglyKConsistent {X D : Type*} [DecidableEq X] [Fintype X]
    {P : BinaryCSP X D} {dom : X → Finset D} {d : X ≃ Fin (Fintype.card X)} {k : ℕ}
    (hk : P.orderWidth d < k)
    (hs : StronglyKConsistent P dom k) : BacktrackFree P dom d := by
  intro y τ hsupp hτ
  have hle : P.vertexWidth d y ≤ P.orderWidth d := Finset.le_sup (Finset.mem_univ y)
  have hjk : P.vertexWidth d y + 1 ≤ k := le_trans (Nat.succ_le_succ hle) hk
  exact exists_extend_of_kConsistent (hs _ hjk) hsupp hτ

/-- **A backtrack-free ordering exists above the width** (Freuder, Theorem 1 (2); Kumar,
Theorem 1). Let $P$ be a binary CSP with finitely many variables whose ordinary width is less
than $k$. If $P$ is strongly $k$-consistent within domains $\mathrm{dom}$, then some ordering of
its variables is backtrack-free within $\mathrm{dom}$. -/
theorem exists_backtrackFree_of_stronglyKConsistent {X D : Type*} [DecidableEq X] [Fintype X]
    {P : BinaryCSP X D} {dom : X → Finset D} {k : ℕ} (hk : P.constraintWidth < k)
    (hs : StronglyKConsistent P dom k) : ∃ d : X ≃ Fin (Fintype.card X), BacktrackFree P dom d := by
  obtain ⟨d, hd⟩ := BinaryCSP.exists_orderWidth_eq_constraintWidth P
  have hk' : P.orderWidth d < k := by
    rw [hd]
    exact hk
  exact ⟨d, backtrackFree_of_stronglyKConsistent hk' hs⟩

private theorem sc_b_extend_support {X D : Type*} [DecidableEq X] [Fintype X]
    {P : BinaryCSP X D} {dom : X → Finset D} {d : X ≃ Fin (Fintype.card X)}
    (h : BacktrackFree P dom d) {m : ℕ} {τ : X → Option D}
    (hsupp : ∀ x, (τ x).isSome ↔ (d x : ℕ) < m) (hτ : IsPartialSolution P dom τ)
    (t : ℕ) :
    ∃ τ' : X → Option D, IsPartialSolution P dom τ' ∧
      (∀ x, (τ' x).isSome ↔ (d x : ℕ) < m + t) ∧
      ∀ x, ∀ a ∈ τ x, a ∈ τ' x := by
  induction t generalizing m τ with
  | zero =>
    exact ⟨τ, hτ, by simpa using hsupp, fun x a hax => hax⟩
  | succ t ih =>
    by_cases hlt : m < Fintype.card X
    · obtain ⟨y, hdy⟩ : ∃ y : X, (d y : ℕ) = m := ⟨d.symm ⟨m, hlt⟩, by simp⟩
      have hsupp' : ∀ x, (τ x).isSome ↔ d x < d y := by
        intro x
        rw [hsupp x]
        exact (by rw [hdy] : (d x : ℕ) < m ↔ (d x : ℕ) < (d y : ℕ)).trans
          Fin.lt_def.symm
      obtain ⟨b, -, hbτ⟩ := h y τ hsupp' hτ
      have hsup_upd :
          ∀ x, ((Function.update τ y (some b)) x).isSome ↔ (d x : ℕ) < m + 1 := by
        intro x
        have hpos : x = y ↔ (d x : ℕ) = m := by
          rw [← d.injective.eq_iff, Fin.ext_iff, hdy]
        rw [Function.pred_update (fun ⦃_⦄ (o : Option D) => o.isSome = true)]
        simp [ne_eq, hpos, hsupp x]
        omega
      obtain ⟨τ', hτ', hsupp'', hsub⟩ := ih (m := m + 1) hsup_upd hbτ
      have heq : m + 1 + t = m + (t + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 t]
      refine ⟨τ', hτ', ?_, fun x a hax => hsub x _ ?_⟩
      · intro x
        have hxx := hsupp'' x
        rw [heq] at hxx
        exact hxx
      · by_cases hxy : x = y
        · rw [hxy] at hax
          exfalso
          have hsome : (τ y).isSome := by
            cases hh : τ y with
            | none => simp [hh] at hax
            | some _ => simp
          have hcon := (hsupp y).mp hsome
          rw [hdy] at hcon
          exact lt_irrefl _ hcon
        · rw [Function.update_of_ne hxy]
          exact hax
    · obtain ⟨τ', hτ', hsupp'', hsub⟩ := ih hsupp hτ
      refine ⟨τ', hτ', ?_, hsub⟩
      intro x
      have hxN : (d x : ℕ) < Fintype.card X := (d x).2
      have hge : Fintype.card X ≤ m := Nat.le_of_not_lt hlt
      rw [hsupp'' x]
      constructor
      · intro hh
        exact Nat.lt_add_one_of_lt hh
      · intro _
        exact lt_of_lt_of_le hxN (le_trans hge (Nat.le_add_right m t))

/-- **Every consistent prefix of a backtrack-free ordering extends to a solution.** Let $d$
be a backtrack-free ordering of the variables of a binary CSP $P$ within domains
$\mathrm{dom}$. Every partial solution of $P$ within $\mathrm{dom}$ that assigns exactly the
variables in the first $m$ positions of $d$ extends to a solution of $P$ within
$\mathrm{dom}$. -/
theorem BacktrackFree.exists_isSolution_extend {X D : Type*} [DecidableEq X] [Fintype X]
    {P : BinaryCSP X D} {dom : X → Finset D} {d : X ≃ Fin (Fintype.card X)}
    (h : BacktrackFree P dom d) {m : ℕ} {τ : X → Option D}
    (hsupp : ∀ x, (τ x).isSome ↔ (d x : ℕ) < m) (hτ : IsPartialSolution P dom τ) :
    ∃ σ, IsSolution P dom σ ∧ ∀ x, ∀ a ∈ τ x, σ x = a := by
  obtain ⟨τ', hτ', hsupp', hsub⟩ :=
    sc_b_extend_support h hsupp hτ (Fintype.card X - m)
  have hcov : ∀ x, (τ' x).isSome := by
    intro x
    rw [hsupp' x]
    have hxN : (d x : ℕ) < Fintype.card X := (d x).2
    have hNm : Fintype.card X ≤ m + (Fintype.card X - m) := by
      by_cases hle : m ≤ Fintype.card X
      · rw [Nat.add_comm m (Fintype.card X - m), Nat.sub_add_cancel hle]
      · have hge : Fintype.card X ≤ m := Nat.le_of_not_ge hle
        exact le_trans hge (Nat.le_add_right m _)
    exact lt_of_lt_of_le hxN hNm
  have hex : ∀ x, ∃ a, τ' x = some a := by
    intro x
    have hsome := hcov x
    cases h : τ' x with
    | none => simp [h] at hsome
    | some a => exact ⟨a, rfl⟩
  choose σ hσ using hex
  refine ⟨σ, ?_, ?_⟩
  · constructor
    · intro x
      apply hτ'.1 x (σ x)
      simp [hσ x]
    · intro e he
      refine hτ'.2 e he _ ?_ _ ?_
      · simp [hσ e.1]
      · simp [hσ e.2]
  · intro x a hax
    have hax' := hsub x a hax
    simp [hσ x] at hax'
    exact hax'

/-- **A backtrack-free ordering gives a solution.** If some ordering of the variables of a binary
CSP $P$ is backtrack-free within domains $\mathrm{dom}$, then $P$ has a solution within
$\mathrm{dom}$. -/
theorem BacktrackFree.exists_isSolution {X D : Type*} [DecidableEq X] [Fintype X]
    {P : BinaryCSP X D} {dom : X → Finset D} {d : X ≃ Fin (Fintype.card X)}
    (h : BacktrackFree P dom d) : ∃ σ, IsSolution P dom σ := by
  have hsupp : ∀ x, ((fun _ => (none : Option D)) x).isSome ↔ (d x : ℕ) < 0 :=
    fun x => iff_of_false (by simp) (Nat.not_add_one_le_zero _)
  have hτ : IsPartialSolution P dom (fun _ => none) := by
    constructor
    · intro x a ha
      simp at ha
    · intro e he a ha b hb
      simp at ha
  obtain ⟨σ, hσ, -⟩ :=
    BacktrackFree.exists_isSolution_extend h (m := 0) (τ := fun _ => none) hsupp hτ
  exact ⟨σ, hσ⟩

/-- **Strong consistency above the width gives a solution.** Let $P$ be a binary CSP with
finitely many variables whose ordinary width is less than $k$. If $P$ is strongly
$k$-consistent within domains $\mathrm{dom}$, then $P$ has a solution within $\mathrm{dom}$. -/
theorem exists_isSolution_of_stronglyKConsistent {X D : Type*} [DecidableEq X] [Fintype X]
    {P : BinaryCSP X D} {dom : X → Finset D} {k : ℕ} (hk : P.constraintWidth < k)
    (hs : StronglyKConsistent P dom k) : ∃ σ, IsSolution P dom σ := by
  obtain ⟨d, hd⟩ := exists_backtrackFree_of_stronglyKConsistent hk hs
  exact BacktrackFree.exists_isSolution hd

end Cslib.Algorithms.Lean.ArcConsistency

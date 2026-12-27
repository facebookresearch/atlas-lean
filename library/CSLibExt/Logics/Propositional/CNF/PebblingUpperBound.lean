/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Pebbling
public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth
import Mathlib.Data.Finset.Max

/-!
# Pebbling formulas have linear-size resolution refutations

For a directed acyclic graph $G$ with $n$ vertices, a unique sink and in-degree at most $2$, the
pebbling formula $\mathrm{Peb}_G$ has a resolution refutation of size $O(n)$ and width at most
$3$, and for every non-constant Boolean function $f$ of arity $\ell$ the substituted formula
$\mathrm{Peb}_G[f]$ has one of size $2^{O(\ell)} n$ and width $O(\ell)$. Explicitly, there are
refutations with at most $7n + 4$ lines of width at most $3$, and with at most $2^{3\ell + 2} n$
lines of width at most $3 \ell$.

## Main results

* `Cslib.Logic.LegacyPL.Pebbling.pebblingFormula_refutation_upper_bound`: the page's statement.
* `Cslib.Logic.LegacyPL.Pebbling.Dag.exists_refutation_formula`: a refutation of the pebbling
  formula with at most $7n + 4$ lines of width at most $3$.
* `Cslib.Logic.LegacyPL.Pebbling.Block.exists_refutation_substitute`: a refutation of the
  substituted pebbling formula with at most $2^{3\ell + 2} n$ lines of width at most $3\ell$.

## Conventions

* Pebbling formula, substituted formula: main's `Cslib.Logic.LegacyPL.Pebbling.Dag.formula` and
  `Cslib.Logic.LegacyPL.Pebbling.Block.substitute`, finite sets of clauses; a refutation of `F` is
  an `IsResolutionRefutation` of any list `φ` with `φ.toFinset.image List.toFinset = F`.
* Size, width: the number of lines and `Cslib.Logic.LegacyPL.CNF.derivationWidth`.
* $O(n)$, $2^{O(\ell)} n$: one constant $C$ for all graphs ($\exists C, \forall G$), and one
  constant $c$ for all $\ell$, $f$ and graphs ($\exists c, \forall \ell, f, G$).

Related: `Cslib.Logic.LegacyPL.Pebbling.pebblingFormula_spec`,
`MathlibExt.Logic.SupercriticalTradeoffsWanted.Refutation`,
`MathlibExt.Logic.SupercriticalTradeoffsWanted.refutationSize`,
`MathlibExt.Logic.SupercriticalTradeoffsWanted.decisionTreeRefutation`.
-/

public section

namespace Cslib.Logic.LegacyPL.Pebbling

open CNF

/-- Appending one line that follows the earlier lines keeps a resolution derivation. -/
private theorem isResolutionDerivation_concat {φ : CNF} {π : List CNFClause} {C : CNFClause}
    (hπ : IsResolutionDerivation φ π) (hC : IsResolutionStep φ π C) :
    IsResolutionDerivation φ (π ++ [C]) := by
  intro i hi
  rw [List.length_append, List.length_singleton, Nat.lt_succ_iff, Nat.le_iff_lt_or_eq] at hi
  rcases hi with hi | rfl
  · rw [List.getElem_append_left hi, List.take_append_of_le_length hi.le]
    exact hπ i hi
  · rw [List.getElem_concat_length rfl, List.take_left' rfl]
    exact hC

/-- A clause all of whose literals are falsified by a list of literals has width at most the
length of the list. -/
private theorem width_le_length_of_falsified {C : CNFClause} {ρ : List (ℕ × Bool)}
    (h : ∀ l ∈ C, (l.1, !l.2) ∈ ρ) : C.width ≤ ρ.length := by
  have hinj : Function.Injective fun l : ℕ × Bool => (l.1, !l.2) := by
    rintro ⟨x, b⟩ ⟨y, c⟩ hxy
    simp only [Prod.mk.injEq, Bool.not_inj_iff] at hxy
    rw [hxy.1, hxy.2]
  calc C.width = (C.toFinset.image fun l : ℕ × Bool => (l.1, !l.2)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ρ.toFinset.card := Finset.card_le_card fun m hm => by
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
        exact List.mem_toFinset.mpr (h l (List.mem_toFinset.mp hl))
    _ ≤ ρ.length := List.toFinset_card_le ρ

/-- **Deriving a clause falsified by a partial assignment.** Let $\varphi$ be a CNF formula, $\pi$
a resolution derivation from $\varphi$, $\rho$ a list of literals read as a partial assignment and
$X$ a list of variables. Suppose that for every list of literals $\tau$ that contains, for every
$x \in X$, the literal $(x, \mathrm{true})$ or the literal $(x, \mathrm{false})$, some clause of
$\varphi$ or line of $\pi$ has all its literals falsified by $\tau$ and $\rho$ together, where a
literal $(y, b)$ is falsified by a list containing $(y, \lnot b)$. Then $\pi$ extends by at most
$2^{|X| + 1} - 1$ lines, each of width at most $|\rho| + |X|$, to a resolution derivation from
$\varphi$ one of whose lines has all its literals falsified by $\rho$.

Source: derived here. -/
theorem exists_derivation_falsified (φ : CNF) (X : List ℕ) :
    ∀ (π : List CNFClause) (ρ : List (ℕ × Bool)), IsResolutionDerivation φ π →
      (∀ τ : List (ℕ × Bool), (∀ x ∈ X, (x, true) ∈ τ ∨ (x, false) ∈ τ) →
        ∃ C ∈ φ ++ π, ∀ l ∈ C, (l.1, !l.2) ∈ τ ++ ρ) →
      ∃ σ : List CNFClause, IsResolutionDerivation φ (π ++ σ) ∧
        σ.length ≤ 2 ^ (X.length + 1) - 1 ∧ (∀ C ∈ σ, C.width ≤ ρ.length + X.length) ∧
        ∃ D ∈ π ++ σ, ∀ l ∈ D, (l.1, !l.2) ∈ ρ := by
  induction X with
  | nil =>
    intro π ρ hπ hcov
    obtain ⟨C, hC, hfal⟩ := hcov [] (by simp)
    simp only [List.nil_append] at hfal
    rcases List.mem_append.mp hC with hC | hC
    · refine ⟨[C], isResolutionDerivation_concat hπ (Or.inl hC), le_rfl, ?_, C, by simp, hfal⟩
      intro D hD
      rw [List.mem_singleton] at hD
      subst hD
      simpa using width_le_length_of_falsified hfal
    · exact ⟨[], by simpa using hπ, by simp, by simp, C, by simpa using hC, hfal⟩
  | cons x rest ih =>
    intro π ρ hπ hcov
    have hpow : 2 ^ (rest.length + 1 + 1) = 2 * 2 ^ (rest.length + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hone : 1 ≤ 2 ^ (rest.length + 1) := Nat.one_le_two_pow
    -- The branch that sets `x` to `b`, below a derivation `π'` containing `π`.
    have hbranch : ∀ (b : Bool) (π' : List CNFClause), (∀ C ∈ π, C ∈ π') →
        ∀ τ : List (ℕ × Bool), (∀ y ∈ rest, (y, true) ∈ τ ∨ (y, false) ∈ τ) →
          ∃ C ∈ φ ++ π', ∀ l ∈ C, (l.1, !l.2) ∈ τ ++ (x, b) :: ρ := by
      intro b π' hsub τ hτ
      have hτ' : ∀ y ∈ x :: rest, (y, true) ∈ (x, b) :: τ ∨ (y, false) ∈ (x, b) :: τ := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · cases b
          · exact Or.inr List.mem_cons_self
          · exact Or.inl List.mem_cons_self
        · rcases hτ y hy with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr (List.mem_cons_of_mem _ h)
      obtain ⟨C, hC, hfal⟩ := hcov ((x, b) :: τ) hτ'
      refine ⟨C, ?_, fun l hl => ?_⟩
      · rcases List.mem_append.mp hC with hC | hC
        · exact List.mem_append_left _ hC
        · exact List.mem_append_right _ (hsub C hC)
      · have h := hfal l hl
        simp only [List.mem_append, List.mem_cons] at h ⊢
        tauto
    obtain ⟨σ₁, hσ₁, hlen₁, hw₁, D₁, hD₁, hfal₁⟩ :=
      ih π ((x, true) :: ρ) hπ (hbranch true π fun C hC => hC)
    simp only [List.length_cons] at hlen₁ hw₁ ⊢
    by_cases h₁ : (x, false) ∈ D₁
    · obtain ⟨σ₀, hσ₀, hlen₀, hw₀, D₀, hD₀, hfal₀⟩ :=
        ih (π ++ σ₁) ((x, false) :: ρ) hσ₁
          (hbranch false (π ++ σ₁) fun C hC => List.mem_append_left _ hC)
      simp only [List.length_cons] at hw₀
      by_cases h₀ : (x, true) ∈ D₀
      · -- Both branches use `x`: resolve their clauses on `x`.
        have hres : ∀ l ∈ CNFClause.resolvent x D₀ D₁, (l.1, !l.2) ∈ ρ := by
          intro l hl
          rcases CNFClause.mem_resolvent.mp hl with ⟨hl, hne⟩ | ⟨hl, hne⟩
          · rcases List.mem_cons.mp (hfal₀ l hl) with h | h
            · exact absurd (by
                obtain ⟨y, c⟩ := l
                simp only [Prod.mk.injEq] at h
                obtain ⟨rfl, hc⟩ := h
                simp only [Bool.not_eq_false'] at hc
                rw [hc]) hne
            · exact h
          · rcases List.mem_cons.mp (hfal₁ l hl) with h | h
            · exact absurd (by
                obtain ⟨y, c⟩ := l
                simp only [Prod.mk.injEq] at h
                obtain ⟨rfl, hc⟩ := h
                simp only [Bool.not_eq_true'] at hc
                rw [hc]) hne
            · exact h
        have hstep : IsResolutionStep φ (π ++ σ₁ ++ σ₀) (CNFClause.resolvent x D₀ D₁) :=
          Or.inr (Or.inl ⟨x, D₀, hD₀, D₁, List.mem_append_left _ hD₁, h₀, h₁, rfl⟩)
        refine ⟨σ₁ ++ σ₀ ++ [CNFClause.resolvent x D₀ D₁], ?_, ?_, ?_,
          CNFClause.resolvent x D₀ D₁, by simp, hres⟩
        · simpa only [List.append_assoc] using isResolutionDerivation_concat hσ₀ hstep
        · simp only [List.length_append, List.length_singleton]
          omega
        · intro C hC
          simp only [List.mem_append, List.mem_singleton] at hC
          rcases hC with (hC | hC) | rfl
          · have := hw₁ C hC
            omega
          · have := hw₀ C hC
            omega
          · have := width_le_length_of_falsified hres
            omega
      · -- The second branch does not use `x`: its clause is falsified by `ρ`.
        refine ⟨σ₁ ++ σ₀, by simpa only [List.append_assoc] using hσ₀, ?_, ?_, D₀,
          by simpa only [List.append_assoc] using hD₀, fun l hl => ?_⟩
        · simp only [List.length_append]
          omega
        · intro C hC
          rcases List.mem_append.mp hC with hC | hC
          · have := hw₁ C hC
            omega
          · have := hw₀ C hC
            omega
        · rcases List.mem_cons.mp (hfal₀ l hl) with h | h
          · obtain ⟨y, c⟩ := l
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, hc⟩ := h
            simp only [Bool.not_eq_false'] at hc
            exact absurd (hc ▸ hl) h₀
          · exact h
    · -- The first branch does not use `x`: its clause is falsified by `ρ`.
      refine ⟨σ₁, hσ₁, by omega, fun C hC => ?_, D₁, hD₁, fun l hl => ?_⟩
      · have := hw₁ C hC
        omega
      · rcases List.mem_cons.mp (hfal₁ l hl) with h | h
        · obtain ⟨y, c⟩ := l
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, hc⟩ := h
          simp only [Bool.not_eq_true'] at hc
          exact absurd (hc ▸ hl) h₁
        · exact h

/-- Treating the vertices in an order in which every vertex comes after its predecessors: if a
property of derivations and vertices survives appending lines, and a derivation in which every
predecessor of `v` has the property extends by at most `B` lines of width at most `w` to one in
which `v` has it, then some derivation of at most `n * B` lines of width at most `w` gives every
vertex the property. -/
private theorem exists_derivation_of_vertexwise {n : ℕ} (G : Dag n) (φ : CNF) (B w : ℕ)
    (Good : List CNFClause → Fin n → Prop) (hmono : ∀ π σ u, Good π u → Good (π ++ σ) u)
    (hstep : ∀ (π : List CNFClause) (v : Fin n), IsResolutionDerivation φ π →
      (∀ u ∈ G.pred v, Good π u) →
      ∃ σ, IsResolutionDerivation φ (π ++ σ) ∧ σ.length ≤ B ∧ (∀ C ∈ σ, C.width ≤ w) ∧
        Good (π ++ σ) v) :
    ∃ π, IsResolutionDerivation φ π ∧ π.length ≤ n * B ∧ (∀ C ∈ π, C.width ≤ w) ∧
      ∀ v, Good π v := by
  have key : ∀ k ≤ n, ∃ P : Finset (Fin n), P.card = k ∧ ∃ π, IsResolutionDerivation φ π ∧
      π.length ≤ k * B ∧ (∀ C ∈ π, C.width ≤ w) ∧ ∀ u ∈ P, Good π u := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨∅, rfl, [], fun i hi => absurd hi (Nat.not_lt_zero i), by simp, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨P, hP, π, hπ, hlen, hw, hgood⟩ := ih (Nat.le_of_succ_le hk)
      have hne : (Finset.univ \ P).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        have := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image _ G.rank hne
      have hvP : v ∉ P := (Finset.mem_sdiff.mp hv).2
      have hpred : ∀ u ∈ G.pred v, Good π u := fun u hu => hgood u (by
        by_contra hu'
        exact absurd (hmin u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu'⟩))
          (Nat.not_le.mpr (G.rank_lt hu)))
      obtain ⟨σ, hσ, hlenσ, hwσ, hgv⟩ := hstep π v hπ hpred
      refine ⟨insert v P, by rw [Finset.card_insert_of_notMem hvP, hP], π ++ σ, hσ, ?_, ?_, ?_⟩
      · rw [List.length_append, Nat.succ_mul]
        omega
      · intro C hC
        rcases List.mem_append.mp hC with hC | hC
        · exact hw C hC
        · exact hwσ C hC
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hgv
        · exact hmono π σ u (hgood u hu)
  obtain ⟨P, hP, π, hπ, hlen, hw, hgood⟩ := key n le_rfl
  have hPuniv : P = Finset.univ := Finset.eq_univ_of_card P (by rw [hP, Fintype.card_fin])
  exact ⟨π, hπ, hlen, hw, fun v => hgood v (hPuniv ▸ Finset.mem_univ v)⟩

/-- **A resolution refutation of a pebbling formula with at most $7n + 4$ lines.** Let $G$ be a
directed acyclic graph with $n$ vertices and a unique sink in which every vertex has in-degree at
most $2$. The pebbling formula $\mathrm{Peb}_G$ has a resolution refutation of at most $7n + 4$
lines, each of width at most $3$. Here $\mathrm{Peb}_G$ is any list of clauses whose set of
clauses, each read as a set of literals, is the pebbling formula.

Source: derived here. -/
theorem Dag.exists_refutation_formula {n : ℕ} (G : Dag n) (φ : CNF)
    (hφ : φ.toFinset.image List.toFinset = G.formula) :
    ∃ π, IsResolutionRefutation φ π ∧ π.length ≤ 7 * n + 4 ∧ derivationWidth π ≤ 3 := by
  -- The derivation is built vertex by vertex, each step by `exists_derivation_falsified`, a
  -- decision tree on a few variables.
  classical
  have hmem : ∀ D ∈ G.formula, ∃ A ∈ φ, A.toFinset = D := fun D hD => by
    rw [← hφ] at hD
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hD
    exact ⟨A, List.mem_toFinset.mp hA, rfl⟩
  obtain ⟨π, hπ, hlen, hw, hgood⟩ := exists_derivation_of_vertexwise G φ 7 3
    (fun π u => ∃ D ∈ π, ∀ l ∈ D, (l.1, !l.2) ∈ [(u.val, false)])
    (fun π σ u ⟨D, hD, h⟩ => ⟨D, List.mem_append_left σ hD, h⟩)
    (fun π v hπ hpred => by
      obtain ⟨A, hA, hAeq⟩ := hmem (G.vertexClause v)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
      obtain ⟨σ, hσ, hlen, hw, D, hD, hfal⟩ := exists_derivation_falsified φ
        ((G.pred v).toList.map Fin.val) π [(v.val, false)] hπ (fun τ hτ => by
          by_cases h : ∃ u ∈ G.pred v, (u.val, false) ∈ τ
          · obtain ⟨u, hu, hut⟩ := h
            obtain ⟨D, hD, hfal⟩ := hpred u hu
            refine ⟨D, List.mem_append_right φ hD, fun l hl => ?_⟩
            rw [List.mem_singleton.mp (hfal l hl)]
            exact List.mem_append_left _ hut
          · simp only [not_exists, not_and] at h
            refine ⟨A, List.mem_append_left π hA, fun l hl => ?_⟩
            have hl' : l ∈ G.vertexClause v := hAeq ▸ List.mem_toFinset.mpr hl
            rcases Finset.mem_insert.mp hl' with rfl | hl'
            · exact List.mem_append_right τ List.mem_cons_self
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl'
              have hcov := hτ u.val (List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩)
              exact List.mem_append_left _ (hcov.resolve_right (h u hu)))
      have hX : ((G.pred v).toList.map Fin.val).length ≤ 2 := by
        simpa using G.indegree v
      refine ⟨σ, hσ, ?_, fun C hC => ?_, D, hD, hfal⟩
      · calc σ.length ≤ 2 ^ (((G.pred v).toList.map Fin.val).length + 1) - 1 := hlen
          _ ≤ 2 ^ (2 + 1) - 1 :=
            Nat.sub_le_sub_right (Nat.pow_le_pow_right Nat.two_pos (by omega)) 1
      · have := hw C hC
        have h1 : ([(v.val, false)] : List (ℕ × Bool)).length = 1 := rfl
        omega)
  obtain ⟨S, hS, hSeq⟩ := hmem G.sinkClause (Finset.mem_insert_self _ _)
  obtain ⟨σ, hσ, hlenσ, hwσ, D, hD, hfal⟩ := exists_derivation_falsified φ [G.sink.val] π []
    hπ (fun τ hτ => by
      rcases hτ G.sink.val List.mem_cons_self with ht | hf
      · refine ⟨S, List.mem_append_left π hS, fun l hl => ?_⟩
        have hl' : l ∈ G.sinkClause := hSeq ▸ List.mem_toFinset.mpr hl
        rw [Dag.sinkClause, Finset.mem_singleton] at hl'
        subst hl'
        simpa using ht
      · obtain ⟨D, hD, hfal⟩ := hgood G.sink
        refine ⟨D, List.mem_append_right φ hD, fun l hl => ?_⟩
        rw [List.mem_singleton.mp (hfal l hl)]
        simpa using hf)
  refine ⟨π ++ σ ++ [[]], ⟨isResolutionDerivation_concat hσ
    (Or.inr (Or.inr ⟨D, hD, fun l hl => absurd (hfal l hl) List.not_mem_nil⟩)),
    List.getLast?_concat⟩, ?_, ?_⟩
  · have h3 : σ.length ≤ 3 := hlenσ
    simp only [List.length_append, List.length_singleton]
    omega
  · refine List.max_le_of_forall_le _ _ (List.forall_mem_map.mpr fun C hC => ?_)
    simp only [List.mem_append, List.mem_singleton] at hC
    rcases hC with (hC | hC) | rfl
    · exact hw C hC
    · have := hwσ C hC
      have h1 : ([] : List (ℕ × Bool)).length + [G.sink.val].length = 1 := rfl
      omega
    · simp [CNFClause.width]

/-- **A resolution refutation of a substituted pebbling formula with at most $2^{3\ell + 2} n$
lines.** Let $G$ be a directed acyclic graph with $n$ vertices and a unique sink in which every
vertex has in-degree at most $2$, and let $f$ be a non-constant Boolean function of arity
$\ell$. The substituted pebbling formula $\mathrm{Peb}_G[f]$ has a resolution refutation of at
most $2^{3\ell + 2} n$ lines, each of width at most $3\ell$. Here $\mathrm{Peb}_G[f]$ is any list
of clauses whose set of clauses, each read as a set of literals, is the substituted pebbling
formula.

Source: derived here. -/
theorem Block.exists_refutation_substitute {ℓ n : ℕ} (f : Block ℓ) (G : Dag n) (φ : CNF)
    (hφ : φ.toFinset.image List.toFinset = f.substitute G.formula) :
    ∃ π, IsResolutionRefutation φ π ∧ π.length ≤ 2 ^ (3 * ℓ + 2) * n ∧
      derivationWidth π ≤ 3 * ℓ := by
  -- The derivation is built vertex by vertex, each step by `exists_derivation_falsified`, a
  -- decision tree on a few variables.
  classical
  have hmem : ∀ D ∈ f.substitute G.formula, ∃ A ∈ φ, A.toFinset = D := fun D hD => by
    rw [← hφ] at hD
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hD
    exact ⟨A, List.mem_toFinset.mp hA, rfl⟩
  -- The literals of a maxterm are falsified by the block values it rules out.
  have hmax : ∀ {x : ℕ} {a : Fin ℓ → Bool} {m : ℕ × Bool}, m ∈ Block.maxterm x a →
      ∃ i : Fin ℓ, (m.1, !m.2) = (Nat.pair x i.val, a i) := fun hm => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨i, by simp⟩
  -- The block values that a list of literals `τ` sets to true.
  let b (τ : List (ℕ × Bool)) (x : ℕ) : Fin ℓ → Bool := fun i =>
    decide ((Nat.pair x i.val, true) ∈ τ)
  have hb : ∀ (τ : List (ℕ × Bool)) (x : ℕ) (i : Fin ℓ),
      ((Nat.pair x i.val, true) ∈ τ ∨ (Nat.pair x i.val, false) ∈ τ) →
        (Nat.pair x i.val, b τ x i) ∈ τ := by
    intro τ x i hcov
    by_cases ht : (Nat.pair x i.val, true) ∈ τ
    · simp [b, ht]
    · simpa [b, ht] using hcov.resolve_left ht
  -- A vertex is done when, for every block value `a` on which `f` is false, some line has all its
  -- literals falsified by setting the block of the vertex to `a`.
  let Good (π : List CNFClause) (u : Fin n) : Prop := ∀ a : Fin ℓ → Bool, f.eval a = false →
    ∃ D ∈ π, ∀ l ∈ D, (l.1, !l.2) ∈ (List.finRange ℓ).map (fun i => (Nat.pair u.val i.val, a i))
  have hmono : ∀ π σ u, Good π u → Good (π ++ σ) u := fun π σ u h a ha => by
    obtain ⟨D, hD, hfal⟩ := h a ha
    exact ⟨D, List.mem_append_left σ hD, hfal⟩
  have hvertex : ∀ (π : List CNFClause) (v : Fin n), IsResolutionDerivation φ π →
      (∀ u ∈ G.pred v, Good π u) → ∀ as : List (Fin ℓ → Bool),
        ∃ σ, IsResolutionDerivation φ (π ++ σ) ∧ σ.length ≤ as.length * 2 ^ (2 * ℓ + 1) ∧
          (∀ C ∈ σ, C.width ≤ 3 * ℓ) ∧ ∀ a ∈ as, f.eval a = false →
            ∃ D ∈ π ++ σ, ∀ l ∈ D,
              (l.1, !l.2) ∈ (List.finRange ℓ).map (fun i => (Nat.pair v.val i.val, a i)) := by
    intro π v hπ hpred as
    induction as with
    | nil => exact ⟨[], by simpa using hπ, by simp, by simp, by simp⟩
    | cons a as ih =>
      obtain ⟨σ', hσ', hlen', hw', hgood'⟩ := ih
      by_cases ha : f.eval a = false
      · let X : List ℕ :=
          (G.pred v).toList.flatMap fun u => (List.finRange ℓ).map fun i => Nat.pair u.val i.val
        have hX : X.length ≤ 2 * ℓ := by
          have hflat : ∀ L : List (Fin n), (L.flatMap fun u =>
              (List.finRange ℓ).map fun i => Nat.pair u.val i.val).length = L.length * ℓ := by
            intro L
            induction L with
            | nil => simp
            | cons u L ihL => simp [List.flatMap_cons, ihL, Nat.succ_mul, Nat.add_comm]
          simp only [X, hflat, Finset.length_toList]
          exact Nat.mul_le_mul_right ℓ (G.indegree v)
        have hXmem : ∀ u ∈ G.pred v, ∀ i : Fin ℓ, Nat.pair u.val i.val ∈ X := fun u hu i =>
          List.mem_flatMap.mpr ⟨u, Finset.mem_toList.mpr hu, List.mem_map.mpr ⟨i, by simp, rfl⟩⟩
        obtain ⟨σa, hσa, hlena, hwa, D, hD, hfal⟩ := exists_derivation_falsified φ X (π ++ σ')
          ((List.finRange ℓ).map fun i => (Nat.pair v.val i.val, a i)) hσ' (fun τ hτ => by
            by_cases h : ∃ u ∈ G.pred v, f.eval (b τ u.val) = false
            · obtain ⟨u, hu, hfu⟩ := h
              obtain ⟨D, hD, hfal⟩ := hmono π σ' u (hpred u hu) (b τ u.val) hfu
              refine ⟨D, List.mem_append_right φ hD, fun l hl => ?_⟩
              obtain ⟨i, -, hi⟩ := List.mem_map.mp (hfal l hl)
              rw [← hi]
              exact List.mem_append_left _ (hb τ u.val i (hτ _ (hXmem u hu i)))
            · simp only [not_exists, not_and, Bool.not_eq_false] at h
              -- The substituted clause of the vertex clause of `v` that these values falsify.
              let cs : G.vertexClause v → Finset Lit := fun l =>
                if l.val.2 then Block.maxterm l.val.1 a else Block.maxterm l.val.1 (b τ l.val.1)
              have hcs : cs ∈ Fintype.piFinset fun l : G.vertexClause v => f.literal l.val := by
                rw [Fintype.mem_piFinset]
                rintro ⟨l, hl⟩
                rcases Finset.mem_insert.mp hl with rfl | hl'
                · exact Finset.mem_image_of_mem _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha]⟩)
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl'
                  exact Finset.mem_image_of_mem _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h u hu]⟩)
              have hD₀ : Finset.univ.biUnion cs ∈ f.substitute G.formula :=
                Finset.mem_biUnion.mpr ⟨G.vertexClause v,
                  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)),
                  Finset.mem_image_of_mem _ hcs⟩
              obtain ⟨A, hA, hAeq⟩ := hmem _ hD₀
              refine ⟨A, List.mem_append_left _ hA, fun m hm => ?_⟩
              have hm' : m ∈ Finset.univ.biUnion cs := hAeq ▸ List.mem_toFinset.mpr hm
              obtain ⟨⟨l, hl⟩, -, hml⟩ := Finset.mem_biUnion.mp hm'
              rcases Finset.mem_insert.mp hl with rfl | hl'
              · obtain ⟨i, hi⟩ := hmax (by simpa [cs] using hml)
                rw [hi]
                exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
              · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl'
                obtain ⟨i, hi⟩ := hmax (by simpa [cs] using hml)
                rw [hi]
                exact List.mem_append_left _ (hb τ u.val i (hτ _ (hXmem u hu i))))
        refine ⟨σ' ++ σa, by simpa only [List.append_assoc] using hσa, ?_, ?_, ?_⟩
        · have hpow : 2 ^ (X.length + 1) ≤ 2 ^ (2 * ℓ + 1) :=
            Nat.pow_le_pow_right Nat.two_pos (by omega)
          rw [List.length_append, List.length_cons, Nat.succ_mul]
          exact Nat.add_le_add hlen' (hlena.trans ((Nat.sub_le _ 1).trans hpow))
        · intro C hC
          rcases List.mem_append.mp hC with hC | hC
          · exact hw' C hC
          · have := hwa C hC
            simp only [List.length_map, List.length_finRange] at this
            omega
        · intro a' ha' hfa'
          rcases List.mem_cons.mp ha' with rfl | ha'
          · exact ⟨D, by simpa only [List.append_assoc] using hD, hfal⟩
          · obtain ⟨D', hD', hfal'⟩ := hgood' a' ha' hfa'
            exact ⟨D', by simpa only [← List.append_assoc] using List.mem_append_left σa hD', hfal'⟩
      · refine ⟨σ', hσ', ?_, hw', fun a' ha' hfa' => ?_⟩
        · rw [List.length_cons, Nat.succ_mul]
          exact hlen'.trans (Nat.le_add_right _ _)
        · rcases List.mem_cons.mp ha' with rfl | ha'
          · exact absurd hfa' ha
          · exact hgood' a' ha' hfa'
  have hcard : (Finset.univ : Finset (Fin ℓ → Bool)).toList.length = 2 ^ ℓ := by
    simp
  obtain ⟨π, hπ, hlen, hw, hgood⟩ := exists_derivation_of_vertexwise G φ
    (2 ^ ℓ * 2 ^ (2 * ℓ + 1)) (3 * ℓ) Good hmono (fun π v hπ hpred => by
      obtain ⟨σ, hσ, hlenσ, hwσ, hgoodσ⟩ := hvertex π v hπ hpred
        (Finset.univ : Finset (Fin ℓ → Bool)).toList
      exact ⟨σ, hσ, hcard ▸ hlenσ, hwσ, fun a ha => hgoodσ a (Finset.mem_toList.mpr
        (Finset.mem_univ a)) ha⟩)
  -- The sink: refute the canonical CNFs of `f` and of its negation on the block of the sink.
  let z := G.sink
  let X : List ℕ := (List.finRange ℓ).map fun i => Nat.pair z.val i.val
  have hXmem : ∀ i : Fin ℓ, Nat.pair z.val i.val ∈ X := fun i =>
    List.mem_map.mpr ⟨i, by simp, rfl⟩
  obtain ⟨σ, hσ, hlenσ, hwσ, D, hD, hfal⟩ := exists_derivation_falsified φ X π [] hπ
    (fun τ hτ => by
      by_cases hfz : f.eval (b τ z.val) = false
      · obtain ⟨D, hD, hfal⟩ := hgood z (b τ z.val) hfz
        refine ⟨D, List.mem_append_right φ hD, fun l hl => ?_⟩
        obtain ⟨i, -, hi⟩ := List.mem_map.mp (hfal l hl)
        rw [← hi]
        exact List.mem_append_left _ (hb τ z.val i (hτ _ (hXmem i)))
      · simp only [Bool.not_eq_false] at hfz
        let cs : G.sinkClause → Finset Lit := fun l => Block.maxterm l.val.1 (b τ l.val.1)
        have hcs : cs ∈ Fintype.piFinset fun l : G.sinkClause => f.literal l.val := by
          rw [Fintype.mem_piFinset]
          rintro ⟨l, hl⟩
          rw [Dag.sinkClause, Finset.mem_singleton] at hl
          subst hl
          exact Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [z, hfz]⟩)
        have hD₀ : Finset.univ.biUnion cs ∈ f.substitute G.formula :=
          Finset.mem_biUnion.mpr ⟨G.sinkClause, Finset.mem_insert_self _ _,
            Finset.mem_image_of_mem _ hcs⟩
        obtain ⟨A, hA, hAeq⟩ := hmem _ hD₀
        refine ⟨A, List.mem_append_left _ hA, fun m hm => ?_⟩
        have hm' : m ∈ Finset.univ.biUnion cs := hAeq ▸ List.mem_toFinset.mpr hm
        obtain ⟨⟨l, hl⟩, -, hml⟩ := Finset.mem_biUnion.mp hm'
        rw [Dag.sinkClause, Finset.mem_singleton] at hl
        subst hl
        obtain ⟨i, hi⟩ := hmax hml
        rw [hi]
        exact List.mem_append_left _ (hb τ z.val i (hτ _ (hXmem i))))
  refine ⟨π ++ σ ++ [[]], ⟨isResolutionDerivation_concat hσ
    (Or.inr (Or.inr ⟨D, hD, fun l hl => absurd (hfal l hl) List.not_mem_nil⟩)),
    List.getLast?_concat⟩, ?_, ?_⟩
  · have hn : 0 < n := Fin.pos G.sink
    have hXlen : X.length = ℓ := by simp [X]
    have hQ : 2 ^ ℓ * 2 ^ (2 * ℓ + 1) = 2 ^ (3 * ℓ + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hQ] at hlen
    have hσ1 : σ.length + 1 ≤ 2 ^ (3 * ℓ + 1) := by
      have h1 : 2 ^ (X.length + 1) ≤ 2 ^ (3 * ℓ + 1) :=
        Nat.pow_le_pow_right Nat.two_pos (by omega)
      have h2 : 1 ≤ 2 ^ (X.length + 1) := Nat.one_le_two_pow
      generalize 2 ^ (X.length + 1) = A at h1 h2 hlenσ
      omega
    calc (π ++ σ ++ [[]]).length = π.length + (σ.length + 1) := by
          simp only [List.length_append, List.length_singleton, Nat.add_assoc]
      _ ≤ n * 2 ^ (3 * ℓ + 1) + 2 ^ (3 * ℓ + 1) * n :=
          Nat.add_le_add hlen (hσ1.trans (Nat.le_mul_of_pos_right _ hn))
      _ = 2 ^ (3 * ℓ + 2) * n := by
          rw [Nat.mul_comm n, ← Nat.two_mul, ← Nat.mul_assoc, ← Nat.pow_succ']
  · refine List.max_le_of_forall_le _ _ (List.forall_mem_map.mpr fun C hC => ?_)
    simp only [List.mem_append, List.mem_singleton] at hC
    rcases hC with (hC | hC) | rfl
    · exact hw C hC
    · have := hwσ C hC
      have hXlen : X.length = ℓ := by simp [X]
      simp only [List.length_nil] at this
      omega
    · simp [CNFClause.width]

/-- **Pebbling formulas have linear-size resolution refutations.** Let $G$ be a directed acyclic
graph with $n$ vertices and a unique sink in which every vertex has in-degree at most $2$. The
pebbling formula $\mathrm{Peb}_G$ has a resolution refutation of size $O(n)$ and width at most
$3$, and for every non-constant Boolean function $f$ of arity $\ell$ the substituted formula
$\mathrm{Peb}_G[f]$ has a resolution refutation of size $2^{O(\ell)} n$ and width $O(\ell)$. That
is, the size of a refutation being its number of lines: there is a constant $C$ such that for
every such $G$, $\mathrm{Peb}_G$ has a refutation of at most $C n$ lines, each of width at most
$3$; and there is a constant $c$ such that for every $\ell$, every non-constant Boolean function
$f$ of arity $\ell$ and every such $G$, $\mathrm{Peb}_G[f]$ has a refutation of at most
$2^{c \ell} n$ lines, each of width at most $c \ell$. Here $\mathrm{Peb}_G$ and
$\mathrm{Peb}_G[f]$ are any lists of clauses whose sets of clauses, each read as a set of
literals, are the pebbling formula and the substituted pebbling formula.

Source: as stated on the repository page
[Pebbling formulas have linear-size resolution refutations](https://github.com/facebookresearch/atlas-lean/blob/71635e454776b13c42fc79db007da51fdac50e7b/graph/roadmap/Logic/proof-theory/proof-complexity/resolution-separations-and-supercritical-tradeoffs/pebbling-upper-bound.md). -/
theorem pebblingFormula_refutation_upper_bound :
    (∃ C : ℕ, ∀ (n : ℕ) (G : Dag n) (φ : CNF), φ.toFinset.image List.toFinset = G.formula →
      ∃ π, IsResolutionRefutation φ π ∧ π.length ≤ C * n ∧ derivationWidth π ≤ 3) ∧
    ∃ c : ℕ, ∀ (ℓ : ℕ) (f : Block ℓ) (n : ℕ) (G : Dag n) (φ : CNF),
      φ.toFinset.image List.toFinset = f.substitute G.formula →
      ∃ π, IsResolutionRefutation φ π ∧ π.length ≤ 2 ^ (c * ℓ) * n ∧
        derivationWidth π ≤ c * ℓ := by
  -- It follows, with `C = 11` and `c = 5`, from `Dag.exists_refutation_formula` and
  -- `Block.exists_refutation_substitute`.
  refine ⟨⟨11, fun n G φ hφ => ?_⟩, ⟨5, fun ℓ f n G φ hφ => ?_⟩⟩
  · obtain ⟨π, hπ, hlen, hw⟩ := G.exists_refutation_formula φ hφ
    have hn : 0 < n := Fin.pos G.sink
    exact ⟨π, hπ, by omega, hw⟩
  · obtain ⟨π, hπ, hlen, hw⟩ := f.exists_refutation_substitute G φ hφ
    -- A non-constant function has at least one argument.
    have hℓ : 1 ≤ ℓ := by
      obtain ⟨a, ha⟩ := f.hasTrue
      obtain ⟨c, hc⟩ := f.hasFalse
      have hac : a ≠ c := fun h => Bool.false_ne_true (hc.symm.trans (h ▸ ha))
      by_contra h0
      have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      exact hac (Subsingleton.elim a c)
    refine ⟨π, hπ, hlen.trans (Nat.mul_le_mul_right n (Nat.pow_le_pow_right Nat.two_pos ?_)),
      hw.trans (Nat.mul_le_mul_right ℓ (by decide))⟩
    omega

end Cslib.Logic.LegacyPL.Pebbling

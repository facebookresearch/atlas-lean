/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.MuCalculus
public import Mathlib.Order.PiLex
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Signatures for a formula of the modal μ-calculus

The μ-binders of a formula are listed so that an enclosing binder comes before every binder
inside it, and a signature assigns an ordinal to each of them; signatures are compared
lexicographically.

## Main definitions

* `Cslib.Modal.MuCalculus.MuFormula.subformulaAt`: the subformula at a position.
* `Cslib.Modal.MuCalculus.MuFormula.muBinders`: the μ-binder occurrences, in pre-order.
* `Cslib.Modal.MuCalculus.MuFormula.Signature`: signatures, with the lexicographic order.

## Main results

* `Cslib.Modal.MuCalculus.MuFormula.mem_muBinders_iff`: the list holds exactly the μ-binder
  occurrences.
* `Cslib.Modal.MuCalculus.MuFormula.nodup_muBinders`: each occurrence is listed once.
* `Cslib.Modal.MuCalculus.MuFormula.le_of_prefix_muBinders`: the page's listing condition, that
  `i ≤ j` whenever the `j`-th binder lies inside the `i`-th.

## Implementation notes

Formulas are main's `Cslib.Modal.MuCalculus.MuFormula`, with de Bruijn variables and negation
only on atoms, so a μ-binder is a subformula `μ ψ` and binds the variable `0` of `ψ`. An
occurrence of a subformula is recorded with its position, the list of argument indices on the
way from the root: `0` for the left argument of `∧` and `∨` and for the argument of `□`, `◇`,
`μ` and `ν`, and `1` for the right argument of `∧` and `∨`. Recording positions keeps equal
subformulas at different places apart. An occurrence lies inside another when the position of
the second is a proper prefix of the position of the first. The listing is the pre-order one: a
μ-binder comes before the binders inside it, and the binders of a left argument come before
those of a right argument. The order on signatures is Mathlib's lexicographic order on
`Lex (Fin n → Ordinal)`.

## References

* [J. Bradfield and C. Stirling, *Modal Mu-Calculi* (authors' preprint of 15 November 2005,
  §3.6, p. 11, with positive normal form from §3.3, p. 8) (not read;
  unverified)][bradfield2005modalmucalculi]
-/

@[expose] public section

namespace Cslib.Modal.MuCalculus.MuFormula

universe u v

variable {Atom : Type u}

/-- **The subformula at a position.** For a μ-calculus formula $\varphi$ and a position $p$, a
finite list of argument indices, the subformula of $\varphi$ at $p$ is $\varphi$ itself for the
empty position, and is found for a position $k :: p$ by following the argument with index $k$
and then $p$: index $0$ names the left argument of a conjunction or disjunction and the argument
of $\Box$, $\Diamond$, $\mu$ and $\nu$, and index $1$ the right argument of a conjunction or
disjunction. It is $\mathrm{none}$ when the position does not lead to a subformula: for a
nonempty position at an atom, a negated atom, a variable, $\bot$ or $\top$, an index other than
$0$ and $1$ at a conjunction or disjunction, or an index other than $0$ at $\Box$, $\Diamond$,
$\mu$ or $\nu$.

Source: derived here. -/
def subformulaAt : MuFormula Atom → List ℕ → Option (MuFormula Atom)
  | φ, [] => some φ
  | and φ _, 0 :: p => subformulaAt φ p
  | and _ ψ, 1 :: p => subformulaAt ψ p
  | or φ _, 0 :: p => subformulaAt φ p
  | or _ ψ, 1 :: p => subformulaAt ψ p
  | box φ, 0 :: p => subformulaAt φ p
  | dia φ, 0 :: p => subformulaAt φ p
  | mu φ, 0 :: p => subformulaAt φ p
  | nu φ, 0 :: p => subformulaAt φ p
  | _, _ :: _ => none

/-- **The μ-binders of a formula, in pre-order.** For a μ-calculus formula $\varphi$, the list
of its μ-binder occurrences: each is a pair of a position in $\varphi$ (a list of argument
indices, $0$ for the left argument of a conjunction or disjunction and for the argument of
$\Box$, $\Diamond$, $\mu$ and $\nu$, and $1$ for the right argument of a conjunction or
disjunction) and the subformula $\mu\psi$ at that position. The list is empty for an atom, a
negated atom, a variable, $\bot$ and $\top$; for a conjunction or disjunction it lists the
binders of the left argument and then those of the right argument; for $\Box\psi$, $\Diamond\psi$
and $\nu\psi$ it lists the binders of $\psi$; and for $\mu\psi$ it lists the binder $\mu\psi$
itself, at the empty position, and then the binders of $\psi$. Positions of the binders of an
argument are extended by the argument's index.

Source: derived here. -/
def muBinders : MuFormula Atom → List (List ℕ × MuFormula Atom)
  | atom _ => []
  | natom _ => []
  | var _ => []
  | bot => []
  | top => []
  | and φ ψ => (muBinders φ).map (fun o => (0 :: o.1, o.2)) ++
      (muBinders ψ).map (fun o => (1 :: o.1, o.2))
  | or φ ψ => (muBinders φ).map (fun o => (0 :: o.1, o.2)) ++
      (muBinders ψ).map (fun o => (1 :: o.1, o.2))
  | box φ => (muBinders φ).map (fun o => (0 :: o.1, o.2))
  | dia φ => (muBinders φ).map (fun o => (0 :: o.1, o.2))
  | mu φ => ([], mu φ) :: (muBinders φ).map (fun o => (0 :: o.1, o.2))
  | nu φ => (muBinders φ).map (fun o => (0 :: o.1, o.2))

/-- **The listed occurrences are exactly the μ-binders.** For a μ-calculus formula $\varphi$, a
position $p$ and a formula $\chi$, the pair $(p, \chi)$ is in the list of μ-binders of
$\varphi$ if and only if $\chi$ is the subformula of $\varphi$ at $p$ and $\chi$ has the form
$\mu\psi$.

Source: derived here. -/
theorem mem_muBinders_iff (φ : MuFormula Atom) (p : List ℕ) (χ : MuFormula Atom) :
    (p, χ) ∈ muBinders φ ↔ subformulaAt φ p = some χ ∧ ∃ ψ, χ = mu ψ := by
  induction φ generalizing p χ with
  | atom a =>
    rcases p with _ | ⟨k, p⟩
    · constructor
      · simp [muBinders]
      · rintro ⟨h, ψ, rfl⟩
        simp [subformulaAt] at h
    · simp [muBinders, subformulaAt]
  | natom a =>
    rcases p with _ | ⟨k, p⟩
    · constructor
      · simp [muBinders]
      · rintro ⟨h, ψ, rfl⟩
        simp [subformulaAt] at h
    · simp [muBinders, subformulaAt]
  | var n =>
    rcases p with _ | ⟨k, p⟩
    · constructor
      · simp [muBinders]
      · rintro ⟨h, ψ, rfl⟩
        simp [subformulaAt] at h
    · simp [muBinders, subformulaAt]
  | bot =>
    rcases p with _ | ⟨k, p⟩
    · constructor
      · simp [muBinders]
      · rintro ⟨h, ψ, rfl⟩
        simp [subformulaAt] at h
    · simp [muBinders, subformulaAt]
  | top =>
    rcases p with _ | ⟨k, p⟩
    · constructor
      · simp [muBinders]
      · rintro ⟨h, ψ, rfl⟩
        simp [subformulaAt] at h
    · simp [muBinders, subformulaAt]
  | and φ ψ ihφ ihψ =>
    rcases p with _ | ⟨k, p⟩
    · constructor
      · simp [muBinders]
      · rintro ⟨h, ψ, rfl⟩
        simp [subformulaAt] at h
    · rcases k with _ | _ | k
      · simp [muBinders, subformulaAt, ← ihφ]
      · simp [muBinders, subformulaAt, ← ihψ]
      · simp [muBinders, subformulaAt]
  | or φ ψ ihφ ihψ =>
    rcases p with _ | ⟨k, p⟩
    · constructor
      · simp [muBinders]
      · rintro ⟨h, ψ, rfl⟩
        simp [subformulaAt] at h
    · rcases k with _ | _ | k
      · simp [muBinders, subformulaAt, ← ihφ]
      · simp [muBinders, subformulaAt, ← ihψ]
      · simp [muBinders, subformulaAt]
  | box φ ih =>
    rcases p with _ | ⟨k, p⟩
    · constructor
      · simp [muBinders]
      · rintro ⟨h, ψ, rfl⟩
        simp [subformulaAt] at h
    · rcases k with _ | k
      · simp [muBinders, subformulaAt, ← ih]
      · simp [muBinders, subformulaAt]
  | dia φ ih =>
    rcases p with _ | ⟨k, p⟩
    · constructor
      · simp [muBinders]
      · rintro ⟨h, ψ, rfl⟩
        simp [subformulaAt] at h
    · rcases k with _ | k
      · simp [muBinders, subformulaAt, ← ih]
      · simp [muBinders, subformulaAt]
  | mu φ ih =>
    rcases p with _ | ⟨k, p⟩
    · simp only [muBinders, subformulaAt, List.mem_cons, List.mem_map, Prod.mk.injEq,
        Option.some.injEq, true_and]
      constructor
      · rintro (rfl | ⟨_, -, h, -⟩)
        · exact ⟨rfl, φ, rfl⟩
        · exact absurd h (List.cons_ne_nil _ _)
      · rintro ⟨rfl, -⟩
        exact Or.inl rfl
    · rcases k with _ | k
      · simp [muBinders, subformulaAt, ← ih]
      · simp [muBinders, subformulaAt]
  | nu φ ih =>
    rcases p with _ | ⟨k, p⟩
    · constructor
      · simp [muBinders]
      · rintro ⟨h, ψ, rfl⟩
        simp [subformulaAt] at h
    · rcases k with _ | k
      · simp [muBinders, subformulaAt, ← ih]
      · simp [muBinders, subformulaAt]

/-- **Each μ-binder is listed once.** For a μ-calculus formula $\varphi$, the positions in the
list of μ-binders of $\varphi$ are pairwise distinct.

Source: derived here. -/
theorem nodup_muBinders (φ : MuFormula Atom) : ((muBinders φ).map Prod.fst).Nodup := by
  have hinj : ∀ k : ℕ, Function.Injective (List.cons k) := fun k _ _ h => List.cons_injective h
  have hmap : ∀ (k : ℕ) (L : List (List ℕ × MuFormula Atom)),
      (L.map fun o => (k :: o.1, o.2)).map Prod.fst = (L.map Prod.fst).map (List.cons k) := by
    intro k L
    rw [List.map_map, List.map_map]
    rfl
  have hdisj : ∀ (L L' : List (List ℕ × MuFormula Atom)), ∀ a ∈ (L.map Prod.fst).map (List.cons 0),
      ∀ b ∈ (L'.map Prod.fst).map (List.cons 1), a ≠ b := by
    intro L L' a ha b hb hab
    simp only [List.mem_map] at ha hb
    obtain ⟨x, -, rfl⟩ := ha
    obtain ⟨y, -, rfl⟩ := hb
    simp at hab
  induction φ with
  | atom a => simp [muBinders]
  | natom a => simp [muBinders]
  | var n => simp [muBinders]
  | bot => simp [muBinders]
  | top => simp [muBinders]
  | and φ ψ ihφ ihψ =>
    simp only [muBinders, List.map_append, hmap]
    exact List.nodup_append.2 ⟨ihφ.map (hinj 0), ihψ.map (hinj 1), hdisj _ _⟩
  | or φ ψ ihφ ihψ =>
    simp only [muBinders, List.map_append, hmap]
    exact List.nodup_append.2 ⟨ihφ.map (hinj 0), ihψ.map (hinj 1), hdisj _ _⟩
  | box φ ih =>
    simp only [muBinders, hmap]
    exact ih.map (hinj 0)
  | dia φ ih =>
    simp only [muBinders, hmap]
    exact ih.map (hinj 0)
  | mu φ ih =>
    simp only [muBinders, List.map_cons, hmap]
    refine List.nodup_cons.2 ⟨?_, ih.map (hinj 0)⟩
    simp
  | nu φ ih =>
    simp only [muBinders, hmap]
    exact ih.map (hinj 0)

/-- **No listed binder encloses an earlier one.** For a μ-calculus formula $\varphi$, if a
μ-binder occurrence comes before another in the list of μ-binders of $\varphi$, then the
position of the later one is not a prefix of the position of the earlier one: a later binder
neither encloses nor coincides with an earlier one.

Source: derived here. -/
theorem pairwise_muBinders (φ : MuFormula Atom) :
    (muBinders φ).Pairwise (fun a b => ¬b.1 <+: a.1) := by
  induction φ with
  | atom a => simp [muBinders]
  | natom a => simp [muBinders]
  | var n => simp [muBinders]
  | bot => simp [muBinders]
  | top => simp [muBinders]
  | and φ ψ ihφ ihψ =>
    simp only [muBinders]
    refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.2 (ihφ.imp fun h hp => h (by simpa using hp))
    · exact List.pairwise_map.2 (ihψ.imp fun h hp => h (by simpa using hp))
    · intro a ha b hb hp
      simp only [List.mem_map] at ha hb
      obtain ⟨x, -, rfl⟩ := ha
      obtain ⟨y, -, rfl⟩ := hb
      simp at hp
  | or φ ψ ihφ ihψ =>
    simp only [muBinders]
    refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.2 (ihφ.imp fun h hp => h (by simpa using hp))
    · exact List.pairwise_map.2 (ihψ.imp fun h hp => h (by simpa using hp))
    · intro a ha b hb hp
      simp only [List.mem_map] at ha hb
      obtain ⟨x, -, rfl⟩ := ha
      obtain ⟨y, -, rfl⟩ := hb
      simp at hp
  | box φ ih =>
    exact List.pairwise_map.2 (ih.imp fun h hp => h (by simpa using hp))
  | dia φ ih =>
    exact List.pairwise_map.2 (ih.imp fun h hp => h (by simpa using hp))
  | mu φ ih =>
    refine List.pairwise_cons.2 ⟨fun b hb hp => ?_,
      List.pairwise_map.2 (ih.imp fun h hp => h (by simpa using hp))⟩
    simp only [List.mem_map] at hb
    obtain ⟨y, -, rfl⟩ := hb
    simp at hp
  | nu φ ih =>
    exact List.pairwise_map.2 (ih.imp fun h hp => h (by simpa using hp))

/-- **The listing condition for μ-binders.** For a μ-calculus formula $\varphi$, number its
μ-binder occurrences $\mu\psi_1, \dots, \mu\psi_n$ in the order of its list of μ-binders. If
the occurrence $\mu\psi_j$ lies inside the occurrence $\mu\psi_i$ or is that occurrence (the
position of $\mu\psi_i$ is a prefix of the position of $\mu\psi_j$), then $i \le j$.

Source: derived here. -/
theorem le_of_prefix_muBinders (φ : MuFormula Atom) (i j : Fin (muBinders φ).length)
    (h : ((muBinders φ).get i).1 <+: ((muBinders φ).get j).1) : i ≤ j := by
  by_contra hlt
  exact List.pairwise_iff_get.1 (pairwise_muBinders φ) j i (not_le.1 hlt) h

/-- **Signatures for a formula of the modal μ-calculus.** Let $\varphi$ be a μ-calculus formula
and $\mu\psi_1, \dots, \mu\psi_n$ its μ-binders, the occurrences in $\varphi$ of subformulas
of the form $\mu\psi$, listed in pre-order, so that $i \le j$ whenever the occurrence
$\mu\psi_j$ lies inside the occurrence $\mu\psi_i$. A signature for $\varphi$ is an $n$-tuple
$\sigma = (\alpha_1, \dots, \alpha_n)$ of ordinals, one for each μ-binder; the ordinal
$\alpha_i$ is meant as the index of the approximant that interprets $\mu\psi_i$, relative to
the interpretations of the binders enclosing it. For $n = 0$ there is exactly one signature, the
empty tuple. Signatures are ordered lexicographically:
$(\alpha_1, \dots, \alpha_n) < (\beta_1, \dots, \beta_n)$ when $\alpha_i < \beta_i$ for the
least index $i$ with $\alpha_i \neq \beta_i$.

Source: [J. Bradfield and C. Stirling, *Modal Mu-Calculi* (authors' preprint of 15 November 2005,
§3.6, p. 11) (not read; unverified)][bradfield2005modalmucalculi]. -/
abbrev Signature (φ : MuFormula Atom) : Type (v + 1) :=
  Lex (Fin (muBinders φ).length → Ordinal.{v})

end Cslib.Modal.MuCalculus.MuFormula

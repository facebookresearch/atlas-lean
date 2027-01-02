/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.MoraschiniRingCalculus

/-! # Moraschini's Hilbert calculus for a Diophantine equation -/

@[expose] public section

open FirstOrder

namespace Cslib.Logic.Moraschini

/-- The ring signature extended by one new function symbol of arity two. -/
abbrev diophantineLanguage : Language :=
  Language.ring.sum ⟨fun k => PLift (k = 2), fun _ => Empty⟩

/-- The new biconditional, distinct from both binary ring operations. -/
def biconditional : diophantineLanguage.Functions 2 := Sum.inr ⟨rfl⟩

local infix:50 " ⇔ₘ " => biconditional.apply₂
local notation "ringNeg" =>
  Language.Functions.apply₁ (L := diophantineLanguage) (Sum.inl ringFunc.neg)
local notation "Formula" => diophantineLanguage.Term ℕ

/-- Include a ring term in the expanded signature and simultaneously replace its variables
by expanded terms. -/
def instantiateRing {α : Type} (t : Language.ring.Term α) (σ : α → Formula) : Formula :=
  (Language.LHom.sumInl.onTerm t : diophantineLanguage.Term α).subst σ

variable {n : ℕ}

/-- An instance of $P$, the biconditional between the polynomial and zero. The variables
listed for the equation are indexed by $Fin\,n$, allowing unused variables and $n = 0$. -/
def equationGuard (p : Language.ring.Term (Fin n)) (σ : Fin n → Formula) : Formula :=
  instantiateRing p σ ⇔ₘ instantiateRing 0 σ

/-- **The Hilbert calculus attached to a Diophantine equation.** For the ring equation
$p(z_1,\ldots,z_n) \approx 0$ on $n$ distinct variables, take finite derivations from
premises $Γ$ in the ring signature expanded by $\leftrightarrow$. The logical rules
are reflexivity, symmetry, transitivity, and congruence under negation, addition,
multiplication and $\leftrightarrow$ itself. Each pair $(r,s)$ in
`commutativeRingRulePairs` supplies an axiom $r \leftrightarrow s$.

Given $P = p \leftrightarrow 0$, infer $y$ from $x$ and $x \leftrightarrow y$,
infer $x \leftrightarrow y$ from $x$ and $y$, and pass in either direction between
$x$ and $x \leftrightarrow (x \leftrightarrow x)$. Each of these four rules
requires a derivation of $P$. All schemata allow simultaneous substitution by
expanded terms. The images of the four fresh schematic variables are arbitrary,
independent of the substitution for the listed variables of $p$.

Source: [T. Moraschini, *A computational glimpse at the Leibniz and Frege hierarchies*
(arXiv:1908.00922v1, Definition 4.7, pp. 12–13)][moraschini2018computational]
(not read; unverified)
-/
inductive DiophantineHilbertCalculus (p : Language.ring.Term (Fin n)) (Γ : Set Formula) :
    Formula → Prop where
  | hyp {x} : x ∈ Γ → DiophantineHilbertCalculus p Γ x
  | refl (x) : DiophantineHilbertCalculus p Γ (x ⇔ₘ x)
  | symm {x y} : DiophantineHilbertCalculus p Γ (x ⇔ₘ y) →
      DiophantineHilbertCalculus p Γ (y ⇔ₘ x)
  | trans {x y z} : DiophantineHilbertCalculus p Γ (x ⇔ₘ y) →
      DiophantineHilbertCalculus p Γ (y ⇔ₘ z) → DiophantineHilbertCalculus p Γ (x ⇔ₘ z)
  | neg {x y} : DiophantineHilbertCalculus p Γ (x ⇔ₘ y) →
      DiophantineHilbertCalculus p Γ (ringNeg x ⇔ₘ ringNeg y)
  | congr (f : diophantineLanguage.Functions 2) {x y z u} :
      DiophantineHilbertCalculus p Γ (x ⇔ₘ y) → DiophantineHilbertCalculus p Γ (z ⇔ₘ u) →
      DiophantineHilbertCalculus p Γ (f.apply₂ x z ⇔ₘ f.apply₂ y u)
  | mp {σ x y} : DiophantineHilbertCalculus p Γ (equationGuard p σ) →
      DiophantineHilbertCalculus p Γ x → DiophantineHilbertCalculus p Γ (x ⇔ₘ y) →
      DiophantineHilbertCalculus p Γ y
  | pair {σ x y} : DiophantineHilbertCalculus p Γ (equationGuard p σ) →
      DiophantineHilbertCalculus p Γ x → DiophantineHilbertCalculus p Γ y →
      DiophantineHilbertCalculus p Γ (x ⇔ₘ y)
  | intro {σ x} : DiophantineHilbertCalculus p Γ (equationGuard p σ) →
      DiophantineHilbertCalculus p Γ x → DiophantineHilbertCalculus p Γ (x ⇔ₘ (x ⇔ₘ x))
  | elim {σ x} : DiophantineHilbertCalculus p Γ (equationGuard p σ) →
      DiophantineHilbertCalculus p Γ (x ⇔ₘ (x ⇔ₘ x)) → DiophantineHilbertCalculus p Γ x
  | ring (σ : ℕ → Formula) {r s} : (r, s) ∈ commutativeRingRulePairs →
      DiophantineHilbertCalculus p Γ (instantiateRing r σ ⇔ₘ instantiateRing s σ)

namespace DiophantineHilbertCalculus

variable {p : Language.ring.Term (Fin n)} {Γ : Set Formula}

/-- With the same instance of the equation guard available, $x$ and
$x \leftrightarrow (x \leftrightarrow x)$ are interderivable. -/
theorem guarded_iff {σ : Fin n → Formula} (h : DiophantineHilbertCalculus p Γ (equationGuard p σ))
    (x : Formula) :
    DiophantineHilbertCalculus p Γ x ↔ DiophantineHilbertCalculus p Γ (x ⇔ₘ (x ⇔ₘ x)) :=
  ⟨.intro h, .elim h⟩

private theorem instantiateRing_subst (t : Language.ring.Term ℕ)
    (τ : ℕ → Language.ring.Term ℕ) (σ : ℕ → Formula) :
    instantiateRing (t.subst τ) σ = instantiateRing t (fun i => instantiateRing (τ i) σ) := by
  induction t with
  | var => rfl
  | func _ _ ih =>
    simp only [instantiateRing, Language.Term.subst, Language.LHom.onTerm] at ih ⊢
    exact congrArg _ (funext ih)

/-- Given a derivation in `commutativeRingHilbertCalculus`, any expanded substitution
makes the conclusion provably equivalent to the corresponding instance of some original
premise. The biconditional itself needs no premises in the expanded calculus. -/
theorem of_ring_derivation (p : Language.ring.Term (Fin n)) {Δ : Set (Language.ring.Term ℕ)}
    {t : Language.ring.Term ℕ} (h : commutativeRingHilbertCalculus Δ t) (σ : ℕ → Formula) :
    ∃ r ∈ Δ, DiophantineHilbertCalculus p ∅ (instantiateRing r σ ⇔ₘ instantiateRing t σ) := by
  obtain ⟨r, hr, path⟩ := h
  refine ⟨r, hr, ?_⟩
  induction path with
  | refl => exact .refl _
  | tail _ step ih =>
    refine .trans ih ?_
    obtain ⟨a, b, pair, τ, rfl, rfl⟩ := step
    rw [instantiateRing_subst, instantiateRing_subst]
    exact pair.elim (fun h => .ring _ h) (fun h => .symm (.ring _ h))

end DiophantineHilbertCalculus

end Cslib.Logic.Moraschini

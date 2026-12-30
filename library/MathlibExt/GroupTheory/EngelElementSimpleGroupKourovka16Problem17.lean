/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Engel elements in non-abelian simple groups (Kourovka Notebook Problem 16.17)

Kourovka Notebook, Archive of Solved Problems, Problem 16.17 (V. V. Bludov): is it true that a
non-abelian simple group cannot contain Engel elements other than the identity element?
-/

module

public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.EngelSeed.BinarySections
import MathlibExt.GroupTheory.PeriodicGroupSimpleEmbedding

@[expose] public section

namespace MathlibExt.GroupTheory.EngelElementSimpleGroupKourovka16Problem17Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 16.17 (V. V.
Bludov). UnsolvedMath record UM-00701209 (`KOU-16.17`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

An Engel element is a (left) Engel element: `g` with `[h, g, …, g] = 1` for every `h`, the number of
`g`s depending on `h`, where `[x, g] = x⁻¹ g⁻¹ x g`. Simple is Mathlib's `IsSimpleGroup` and
non-abelian is required explicitly; groups are in `Type`.
-/

/-- **Engel element.** An element $g$ of a group $G$ is an Engel element if for every $h \in G$
there is an $n \ge 0$ with $h_n = 1$, where $h_0 = h$ and $h_{i + 1} = [h_i, g]$ with
$[x, g] = x^{-1} g^{-1} x g$; that is, some iterated commutator $[h, g, \dots, g]$ is trivial. -/
def IsEngelElement {G : Type*} [Group G] (g : G) : Prop :=
  ∀ h : G, ∃ n : ℕ, (fun x => x⁻¹ * g⁻¹ * x * g)^[n] h = 1

/-- **Bludov's problem on Engel elements in simple groups (Kourovka 16.17).** The statement that no
non-abelian simple group contains an Engel element other than the identity: for every simple group
$G$ with elements $a$, $b$ such that $ab \ne ba$, every Engel element $g$ of $G$ satisfies $g = 1$.
Here $g$ is an Engel element if for every $h \in G$ some iterated commutator $[h, g, \dots, g]$ is
trivial, where $[x, g] = x^{-1} g^{-1} x g$. -/
def simpleGroupNoNontrivialEngelElement : Prop :=
  ∀ (G : Type) [Group G], IsSimpleGroup G → (∃ a b : G, a * b ≠ b * a) →
    ∀ g : G, IsEngelElement g → g = 1

private theorem isEngelElement_of_sq_eq_one {G : Type} [Group G] (hG : IsPGroup 2 G)
    (i : G) (hi : i * i = 1) : IsEngelElement i := by
  intro x
  let d (y : G) := y⁻¹ * i⁻¹ * y * i
  have inv : i⁻¹ = i := inv_eq_of_mul_eq_one_left hi
  have flip : i⁻¹ * d x * i = (d x)⁻¹ := by
    simp only [d, mul_inv_rev, inv_inv, inv]
    calc
      _ = i * x⁻¹ * i * x * (i * i) := by group
      _ = _ := by rw [hi]; group
  -- Conjugation by i inverts the first commutator, and hence every power of it.
  have step (n : ℕ) : d^[n] (d x) = d x ^ ((-2 : ℤ) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ, zpow_mul]
      have h (m : ℤ) : i⁻¹ * d x ^ m * i = (d x ^ m)⁻¹ := by
        simpa [MulAut.conj_apply, flip, inv_zpow] using
          map_zpow (MulAut.conj i⁻¹).toMonoidHom (d x) m
      change (d x ^ _)⁻¹ * i⁻¹ * d x ^ _ * i = _
      rw [mul_assoc (d x ^ _)⁻¹, mul_assoc (d x ^ _)⁻¹, h]
      group
  obtain ⟨k, hk⟩ := hG (d x)
  refine ⟨k + 1, ?_⟩
  change d^[k + 1] x = 1
  rw [Function.iterate_succ_apply, step, show (-2 : ℤ) = 2 * (-1) by decide, mul_pow, zpow_mul,
    show (2 : ℤ) ^ k = ↑((2 : ℕ) ^ k) by simp, zpow_natCast, hk, one_zpow]

open PeriodicGroupSimpleEmbeddingKourovka11Problem106Wanted

/--
**Non-abelian simple groups can have nontrivial Engel elements (Kourovka 16.17).** There is a
non-abelian simple group $G$ (one with elements $a$, $b$ such that $ab \ne ba$) that contains
an Engel element $g \ne 1$. Here $g$ is an Engel element if for every $h \in G$ some iterated
commutator $[h, g, \dots, g]$ is trivial, where $[x, g] = x^{-1} g^{-1} x g$.

an involution is an Engel element in
any 2-group, so non-abelian simple 2-groups are counterexamples. Simple infinite 2-groups exist
by Archive 4.74(a), from the finitely generated infinite groups of exponent $2^n$ of Ivanov and
Lysënok and Zel'manov's solution of the restricted Burnside problem.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 16.17 (V. V.
Bludov); resolution: V. V. Bludov, letter of 30 March 2006, as recorded in the Kourovka Archive;
infinite simple 2-groups: Kourovka Archive, Problem 4.74(a) (S. V. Ivanov, Int. J. Algebra
Comput. 4 (1994), 1-308; I. G. Lysënok, Izv. Math. 60 (1996), 453-654; E. I. Zel'manov, Math.
USSR-Sb. 72 (1992), 543-565), Kourovka Archive, Problem 16.17 (an involution is an
Engel element in any 2-group, and non-abelian simple 2-groups exist).
-/
public theorem simpleGroupNoNontrivialEngelElement_refuted :
    ¬ simpleGroupNoNontrivialEngelElement := by
  intro h
  obtain ⟨H, grpH, infH, fgH, hH, a, b, ha, hab⟩ := EngelSeed.exists_twoGroup
  obtain ⟨S, grpS, simple, two, j, hj⟩ := embedsInSimpleTwoGroup hH
  have hn : j a * j b ≠ j b * j a := by
    rw [← map_mul, ← map_mul]
    exact hj.ne hab
  have hi : j a * j a = 1 := by rw [← map_mul, ha, map_one]
  have he := h S simple ⟨_, _, hn⟩ _ (isEngelElement_of_sq_eq_one two _ hi)
  exact hn (by rw [he, one_mul, mul_one])

end MathlibExt.GroupTheory.EngelElementSimpleGroupKourovka16Problem17Wanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
import MathlibExt.GroupTheory.FreeGroup.AutQuasimorphism
import MathlibExt.GroupTheory.FreeGroup.ChiralWord
import MathlibExt.GroupTheory.QuasimorphismCommutatorLength
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Commutator length in `Aut F_n` (Kourovka Notebook Problem 14.15)

For `n ≥ 3` let `A` be the automorphism group of the free group of rank `n`. V. G. Bardakov asked
for the least number `k` such that every element of the derived subgroup of `A` is a product of at
most `k` commutators `x y x⁻¹ y⁻¹`. There is no such number, for any `n ≥ 3`: this is
`autFreeGroupCommutatorLengthUnbounded_holds`. The proof does not use acylindrical hyperbolicity.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Problem 14.15 (V. G. Bardakov) (not read; unverified).

UnsolvedMath record
UM-00701000 (`KOU-14.15`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AutFreeGroupCommutatorLengthKourovka14Problem15Wanted

/-- **Products of at most $n$ commutators (Kourovka 14.15).** Let $G$ be a group and $n$ a natural
number. An element $z \in G$ is a product of at most $n$ commutators when there are $m \le n$ and
elements $x_1, y_1, \dots, x_m, y_m \in G$ with $z = [x_1, y_1] \cdots [x_m, y_m]$, where
$[x, y] = xyx^{-1}y^{-1}$; for $m = 0$ the empty product is the identity. -/
def IsProductOfCommutators {G : Type*} [Group G] (n : ℕ) (z : G) : Prop :=
  ∃ l : List (G × G), l.length ≤ n ∧ (l.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod = z

/-- **Unbounded commutator length in Aut(Fₙ) (Kourovka 14.15).** The proposition that for every
$n \ge 3$, writing $F_n$ for the free group on $n$ generators, and for every natural number $k$,
some element of the derived subgroup of $\operatorname{Aut}(F_n)$ is not a product of at most $k$
commutators $xyx^{-1}y^{-1}$ of elements of $\operatorname{Aut}(F_n)$. This is the answer
$k_n = \infty$ to Bardakov's question, which asks for the supremum $k_n$ of the commutator lengths
of the elements of the derived subgroup of $\operatorname{Aut}(F_n)$. -/
def autFreeGroupCommutatorLengthUnbounded : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, ∃ z ∈ commutator (MulAut (FreeGroup (Fin n))),
    ¬ IsProductOfCommutators k z

/-- The square of an inner automorphism of a free group is in the derived subgroup of the
automorphism group. -/
private theorem conj_sq_mem_commutator {β : Type*} (w : FreeGroup β) :
    MulAut.conj w ^ 2 ∈ commutator (MulAut (FreeGroup β)) := by
  let q : FreeGroup β →* Group.Abelianization (MulAut (FreeGroup β)) :=
    Group.Abelianization.of.comp MulAut.conj
  have hgen : ∀ i, q (FreeGroup.of i) ^ 2 = 1 := by
    intro i
    obtain ⟨σ, hσ⟩ := FreeGroup.exists_mulAut_inv i
    have h1 : MulAut.conj (FreeGroup.of i)⁻¹ = σ * MulAut.conj (FreeGroup.of i) * σ⁻¹ := by
      ext x
      rw [← hσ]
      simp [MulAut.mul_apply]
    have h2 : q (FreeGroup.of i)⁻¹ = q (FreeGroup.of i) := by
      change Group.Abelianization.of (MulAut.conj (FreeGroup.of i)⁻¹) = _
      rw [h1, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
      rfl
    rw [map_inv] at h2
    rw [pow_two]
    nth_rewrite 1 [← h2]
    exact inv_mul_cancel _
  have hq : (powMonoidHom 2).comp q = 1 := FreeGroup.ext_hom _ _ hgen
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_pow]
  exact DFunLike.congr_fun hq w

/--
**Commutator length in Aut(Fₙ) is unbounded.** Let $n \ge 3$ and let $F_n$ be the free group on
$n$ generators. For every natural number $k$ there is an element of the derived subgroup of
$\operatorname{Aut}(F_n)$ that is not a product of at most $k$ commutators $xyx^{-1}y^{-1}$ with
$x, y \in \operatorname{Aut}(F_n)$. Equivalently, the supremum $k_n$ of the commutator lengths of
the elements of the derived subgroup of $\operatorname{Aut}(F_n)$ is infinite.

V. G. Bardakov asked for the value of $k_n$ (Kourovka Notebook, Problem 14.15). It also follows from
two theorems in the literature that $k_n$ is infinite: $\operatorname{Aut}(F_n)$ is acylindrically
hyperbolic (Genevois–Horbez), and acylindrically hyperbolic groups have infinite commutator width
(Bestvina–Bromberg–Fujiwara).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Problem 14.15 (V. G. Bardakov) (not read; unverified); resolution: A.
Genevois and C. Horbez, J. Topology 14 (2021), 963-991 (Aut F_n is acylindrically hyperbolic); M.
Bestvina, K. Bromberg and K. Fujiwara, Algebr. Geom. Topol. 19 (2019), 477-489 (acylindrically
hyperbolic groups have infinite commutator width).
-/
theorem autFreeGroupCommutatorLengthUnbounded_holds :
    autFreeGroupCommutatorLengthUnbounded := by
  intro n hn k
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨w, φ, C, hφ, hw⟩ := FreeGroup.exists_isQuasimorphism_mulAut (Fin n)
  have hunb : ∀ R : ℝ, ∃ m : ℕ, R < φ ((MulAut.conj w ^ 2) ^ m) := by
    intro R
    obtain ⟨m, hm⟩ := exists_nat_gt (R + C)
    refine ⟨m, ?_⟩
    have h1 := hw (2 * m)
    rw [pow_mul] at h1
    push_cast at h1
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  obtain ⟨m, hm⟩ := hφ.exists_pow_not_prod_commutators hunb k
  exact ⟨_, pow_mem (conj_sq_mem_commutator w) m, fun ⟨l, hl, hprod⟩ => hm l hl hprod⟩

end MathlibExt.GroupTheory.AutFreeGroupCommutatorLengthKourovka14Problem15Wanted

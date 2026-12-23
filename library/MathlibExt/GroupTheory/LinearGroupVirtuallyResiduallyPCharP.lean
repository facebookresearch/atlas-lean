/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

UnsolvedMath record UM-00700119 (`KOU-2.46`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
Adapted portions: the statements and docstrings from the positive-characteristic part of
Kourovka Notebook Problem 2.46 (Yu. I. Merzlyakov).
-/

module

public import MathlibExt.GroupTheory.LinearGroupVirtuallyResiduallyPKourovka2Problem46CharZeroLinearVirtuallyResiduallyPHolds
import all MathlibExt.GroupTheory.LinearGroupVirtuallyResiduallyPKourovka2Problem46CharZeroLinearVirtuallyResiduallyPHolds

/-!
# Linear groups in characteristic `p` are virtually residually `p`

Use the same finitely generated coefficient ring and congruence kernels as in characteristic
zero. Here any maximal ideal works: the characteristic `p` of the ambient field makes `p` zero
in the coefficient ring. The residue field is finite, and reduction modulo powers of the ideal
separates the elements of the first congruence kernel in finite `p`-groups.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LinearGroupVirtuallyResiduallyPKourovka2Problem46Wanted

/-- Deprecated: `H` is residually a finite `p`-group in quotient form, every non-identity element
surviving in some finite `p`-group quotient of `H`. For prime `p` it is equivalent to
`KourovkaNotebookShared.IsResiduallyFiniteP`, which the statements below now use; the two differ
for non-prime `p`. -/
@[deprecated "Use `KourovkaNotebookShared.IsResiduallyFiniteP` (equivalent for prime `p`)."
  (since := "2026-10-23")]
def IsResiduallyFinitePGroup (p : ℕ) (H : Type) [Group H] : Prop :=
  ∀ h : H, h ≠ 1 → ∃ (N : Subgroup H) (_ : N.Normal), h ∉ N ∧ Finite (H ⧸ N) ∧
    IsPGroup p (H ⧸ N)

/-- Deprecated: the matrix group `G ≤ GLₙ(K)` has a subgroup of finite index that is residually a
finite `p`-group in quotient form (`IsResiduallyFinitePGroup`). For prime `p` it is equivalent to
`IsVirtuallyResiduallyFiniteP`, which the statements below now use; the two differ for non-prime
`p`. -/
@[deprecated "Use `IsVirtuallyResiduallyFiniteP` (equivalent for prime `p`)."
  (since := "2026-10-23")]
def IsVirtuallyResiduallyFinitePGroup (p : ℕ) {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsResiduallyFinitePGroup p H

/-- Kourovka 2.46, characteristic `p > 0`: a finitely generated matrix group over a field of
characteristic `p` has a subgroup of finite index that is residually a finite `p`-group. -/
def charPLinearVirtuallyResiduallyP : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K] [CharP K p] (n : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)), Group.FG G →
    IsVirtuallyResiduallyFiniteP p G

/--
**Finitely generated linear groups in characteristic p are virtually residually p.**

Let $p$ be a prime, $K$ a field of characteristic $p$ and $G$ a finitely generated subgroup of
$\mathrm{GL}_n(K)$. Then $G$ has a subgroup of finite index that is residually a finite $p$-group. A
group $H$ is residually a finite $p$-group if every element $h \ne 1$ lies outside some normal
subgroup of $H$ of index $p^k$ for some $k \ge 0$. This is the positive-characteristic part of the
answer to Kourovka Problem 2.46. (Not read; unverified.)

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.46 (Yu. I.
Merzlyakov); resolution: M. I. Kargapolov, Algebra i Logika 6 (1967), no. 5, 17-20; Yu. I.
Merzlyakov, Soviet Math. Dokl. 8 (1967), 1538-1541; V. P. Platonov, Dokl. Akad. Nauk Belarus. SSR 12
(1968), no. 6, 492-494; A. I. Tokarenko, Proc. Riga Algebr. Sem., 1969, 280-281.
-/
public theorem charPLinearVirtuallyResiduallyP_holds : charPLinearVirtuallyResiduallyP := by
  intro p hp K _ _ n G hFG
  obtain ⟨B, hB, ρ, hρ⟩ := coefficient_ring G hFG
  have : Algebra.FiniteType ℤ B := hB
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℤ B
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  have hzero : (p : B) = 0 :=
    Subtype.ext ((map_natCast B.val p).trans (CharP.cast_eq_zero K p))
  have hpm : (p : B) ∈ m := hzero.symm ▸ m.zero_mem
  have : Finite (B ⧸ m) := finite_residue B p hp m hm hpm
  exact ⟨_, congruence_kernel p hp m hm hpm ρ hρ⟩

end MathlibExt.GroupTheory.LinearGroupVirtuallyResiduallyPKourovka2Problem46Wanted

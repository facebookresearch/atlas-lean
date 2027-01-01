/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import MathlibExt.Combinatorics.YoungTableaux.EqualHookLengths
import MathlibExt.Combinatorics.YoungTableaux.HookLengthFormula
import MathlibExt.RepresentationTheory.SymmetricGroupIrreducible
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Irreducible characters of equal degree of symmetric groups (Kourovka Notebook Problem 16.67)

For every `k`, only finitely many symmetric groups fail to have `k` irreducible complex characters
that share a degree. This settles a problem of A. Moretó in the affirmative.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 16.67 (A. Moretó) (not read;
unverified).
UnsolvedMath record UM-00701259 (`KOU-16.67`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A complex representation of a finite group is determined up to equivalence by its character, and
its dimension is the degree of the character. The theorem is stated for `k` pairwise inequivalent
irreducible representations `Sₙ →* GL_d(ℂ)` of one dimension `d`, irreducibility and equivalence
being as in Problem 16.58.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SymmetricGroupEqualCharacterDegreesKourovka16Problem67Wanted

/-- **Irreducible complex matrix representations (Kourovka 16.67).** Let $G$ be a group and $n$ a
natural number. A homomorphism $\rho \colon G \to \mathrm{GL}_n(\mathbb{C})$ is irreducible when
$n \ge 1$ and every subspace $W$ of $\mathbb{C}^n$ such that $\rho(g) v \in W$ for all $g \in G$
and all $v \in W$ is either $0$ or $\mathbb{C}^n$. -/
def IsIrreducibleRep {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  0 < n ∧ ∀ W : Submodule ℂ (Fin n → ℂ),
    (∀ g : G, ∀ v ∈ W, (ρ g : Matrix (Fin n) (Fin n) ℂ).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

/-- **Equivalent complex matrix representations (Kourovka 16.67).** Let $G$ be a group and $n$ a
natural number. Two homomorphisms $\rho, \sigma \colon G \to \mathrm{GL}_n(\mathbb{C})$ are
equivalent when there is a single invertible matrix $P \in \mathrm{GL}_n(\mathbb{C})$ with
$\sigma(g) = P \rho(g) P^{-1}$ for every $g \in G$. -/
def IsEquivalentRep {G : Type*} [Group G] {n : ℕ}
    (ρ σ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  ∃ P : Matrix.GeneralLinearGroup (Fin n) ℂ, ∀ g : G, σ g = P * ρ g * P⁻¹

/-- **Moretó's conjecture on equal character degrees of symmetric groups.** The statement that, for
each natural number $k$ and all but finitely many $n$, the symmetric group $S_n$ has $k$ pairwise
inequivalent irreducible representations
$\rho_1, \dots, \rho_k \colon S_n \to \mathrm{GL}_d(\mathbb{C})$ in one dimension $d$, which may
depend on $k$ and $n$.

A complex representation of a finite group is determined up to equivalence by its character, and
its dimension is the degree of the character. So the statement says that, for all large $n$, some
number occurs $k$ times or more among the degrees of the irreducible characters of $S_n$. -/
def symmetricGroupManyCharactersOfEqualDegree : Prop :=
  ∀ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (d : ℕ)
    (ρ : Fin k → (Equiv.Perm (Fin n) →* Matrix.GeneralLinearGroup (Fin d) ℂ)),
    (∀ i, IsIrreducibleRep (ρ i)) ∧ ∀ i j, i ≠ j → ¬ IsEquivalentRep (ρ i) (ρ j)

/-! ### Representations by matrices -/

section Transfer

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {d : ℕ}

/-- The matrices of a representation in a basis. -/
private noncomputable def matrixRep (ρ : Representation ℂ G V) (b : Module.Basis (Fin d) ℂ V) :
    G →* Matrix.GeneralLinearGroup (Fin d) ℂ :=
  MonoidHom.toHomUnits (((LinearMap.toMatrixAlgEquiv b).toAlgHom : _ →* _).comp ρ)

private theorem matrixRep_mulVec (ρ : Representation ℂ G V) (b : Module.Basis (Fin d) ℂ V) (g : G)
    (v : V) : (matrixRep ρ b g : Matrix (Fin d) (Fin d) ℂ).mulVec (b.equivFun v) =
      b.equivFun (ρ g v) :=
  LinearMap.toMatrix_mulVec_repr b b (ρ g) v

private theorem isIrreducibleRep_matrixRep (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (b : Module.Basis (Fin d) ℂ V) : IsIrreducibleRep (matrixRep ρ b) := by
  constructor
  · by_contra hd
    obtain rfl : d = 0 := by omega
    have hsub : Subsingleton V := b.equivFun.toEquiv.subsingleton
    obtain ⟨U, U', hne⟩ := exists_pair_ne (Subrepresentation ρ)
    refine hne (Subrepresentation.toSubmodule_injective ?_)
    ext v
    rw [Subsingleton.elim v 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  · intro X hX
    let U : Subrepresentation ρ :=
      { toSubmodule := X.comap (b.equivFun : V →ₗ[ℂ] Fin d → ℂ)
        apply_mem_toSubmodule := fun g v hv ↦ by
          change b.equivFun (ρ g v) ∈ X
          rw [← matrixRep_mulVec]
          exact hX g _ hv }
    have hU : ∀ x, x ∈ X ↔ b.equivFun.symm x ∈ U.toSubmodule := fun x ↦ by
      change x ∈ X ↔ b.equivFun (b.equivFun.symm x) ∈ X
      rw [LinearEquiv.apply_symm_apply]
    refine (eq_bot_or_eq_top U).imp (fun h ↦ ?_) fun h ↦ ?_ <;> ext x <;> rw [hU, h]
    · change b.equivFun.symm x ∈ (⊥ : Submodule ℂ V) ↔ _
      rw [Submodule.mem_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]
    · exact iff_of_true Submodule.mem_top Submodule.mem_top

private theorem nonempty_equiv_of_isEquivalentRep {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} {b : Module.Basis (Fin d) ℂ V} {c : Module.Basis (Fin d) ℂ W}
    (h : IsEquivalentRep (matrixRep ρ b) (matrixRep σ c)) : Nonempty (ρ.Equiv σ) := by
  obtain ⟨P, hP⟩ := h
  let e : V ≃ₗ[ℂ] W := b.equivFun.trans
    ((Matrix.toLin'OfInv (Units.inv_mul P) (Units.mul_inv P)).trans c.equivFun.symm)
  have he : ∀ v, c.equivFun (e v) = (P : Matrix (Fin d) (Fin d) ℂ).mulVec (b.equivFun v) :=
    fun v ↦ c.equivFun.apply_symm_apply _
  refine ⟨Representation.Equiv.mk e fun g ↦ LinearMap.ext fun v ↦ c.equivFun.injective ?_⟩
  change c.equivFun (e (ρ g v)) = c.equivFun (σ g (e v))
  have hPg : (matrixRep σ c g : Matrix (Fin d) (Fin d) ℂ) * P = P * matrixRep ρ b g := by
    rw [← Units.val_mul, ← Units.val_mul, hP g, inv_mul_cancel_right]
  rw [he, ← matrixRep_mulVec, ← matrixRep_mulVec, he, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hPg]

end Transfer

open MathlibExt.Combinatorics.YoungTableaux.HookLength
open MathlibExt.Combinatorics.YoungTableaux.HookLengthWanted
open MathlibExt.RepresentationTheory.SymmetricGroupIrreducible

/-- **Symmetric groups have many irreducible characters of equal degree.** Moretó's conjecture is
true: for each natural number $k$ and all but finitely many $n$, the symmetric group $S_n$ has $k$
pairwise inequivalent irreducible representations
$\rho_1, \dots, \rho_k \colon S_n \to \mathrm{GL}_d(\mathbb{C})$ in one dimension $d$, which may
depend on $k$ and $n$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 16.67 (A. Moretó) (not read;
unverified); resolution: D. A.
Craven, Symmetric group character degrees and hook numbers, Proc. London Math. Soc. (3) 96 (2008),
26-50, arXiv:0709.0897, Theorem 1.2 (the size of a largest set of irreducible characters of S_n of
one degree tends to infinity), the case k = 1 of Theorem 1.1 (for any k and ℓ and all sufficiently
large n, S_n has k disjoint sets of ℓ irreducible characters, equal degrees within each set).
-/
theorem symmetricGroupManyCharactersOfEqualDegree_holds :
    symmetricGroupManyCharactersOfEqualDegree := by
  intro k
  obtain ⟨n₀, h⟩ := YoungDiagram.exists_injective_map_hookLength_eq k
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨μ, hinj, hcard, hhook⟩ := h n hn
  have hcount : ∀ i j, sytCount (μ i) = sytCount (μ j) := by
    intro i j
    have h₁ := sytCount_mul_prod_hookLength (μ i)
    have h₂ := sytCount_mul_prod_hookLength (μ j)
    have h₃ : ∏ c ∈ (μ i).cells, hookLength (μ i) c = ∏ c ∈ (μ j).cells, hookLength (μ j) c :=
      congrArg Multiset.prod (hhook i j)
    rw [hcard, h₃] at h₁
    rw [hcard] at h₂
    exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun c hc ↦ hookLength_pos hc)
      (h₁.trans h₂.symm)
  rcases k with _ | k
  · exact ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  obtain ⟨V, _, _, ρ, hirr, hne, hdim⟩ := exists_isIrreducible_finrank_eq_sytCount n
  let ν : Fin (k + 1) → {μ : YoungDiagram // μ.card = n} := fun i ↦ ⟨μ i, hcard i⟩
  have hd : ∀ i, Module.finrank ℂ (V (ν i)) = sytCount (μ 0) :=
    fun i ↦ (hdim (ν i)).trans (hcount i 0)
  have hfin : ∀ i, FiniteDimensional ℂ (V (ν i)) :=
    fun i ↦ (ρ (ν i)).asModuleEquiv.finiteDimensional
  refine ⟨sytCount (μ 0), fun i ↦ matrixRep (ρ (ν i)) (Module.finBasisOfFinrankEq ℂ _ (hd i)),
    fun i ↦ isIrreducibleRep_matrixRep _ _, fun i j hij h ↦ hij (hinj ?_)⟩
  exact congrArg Subtype.val (hne _ _ (nonempty_equiv_of_isEquivalentRep h))

end MathlibExt.GroupTheory.SymmetricGroupEqualCharacterDegreesKourovka16Problem67Wanted

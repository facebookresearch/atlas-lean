/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.RootOperators
public import Mathlib.LinearAlgebra.Trace

/-!
# Traces of root operators on weight spaces

Traces of endomorphisms on stable subspaces, and the traces of products of opposite root operators
on the weight spaces of a submodule.
-/

@[expose] public section

open Module Set
open MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExt.Algebra.Lie.E8TensorSquare

section TraceOn
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

open Classical in
/-- The trace of an endomorphism on a subspace, and zero if the subspace is not stable. -/
noncomputable def trOn (P : Submodule ℂ M) (φ : Module.End ℂ M) : ℂ :=
  if h : ∀ m ∈ P, φ m ∈ P then LinearMap.trace ℂ P (φ.restrict h) else 0

private theorem trOn_eq {P : Submodule ℂ M} {φ : Module.End ℂ M} (h : ∀ m ∈ P, φ m ∈ P) :
    trOn P φ = LinearMap.trace ℂ P (φ.restrict h) := by rw [trOn, dite_eq_left h]

/-- The trace on a subspace stable under two endomorphisms is additive. -/
theorem trOn_add {P : Submodule ℂ M} {φ ψ : Module.End ℂ M} (h : ∀ m ∈ P, φ m ∈ P)
    (h' : ∀ m ∈ P, ψ m ∈ P) : trOn P (φ + ψ) = trOn P φ + trOn P ψ := by
  rw [trOn_eq h, trOn_eq h', trOn_eq (fun m hm => P.add_mem (h m hm) (h' m hm)), ← map_add]
  congr 1

/-- The trace of `-φ` on a subspace stable under `φ` is minus that of `φ`. -/
theorem trOn_neg {P : Submodule ℂ M} {φ : Module.End ℂ M} (h : ∀ m ∈ P, φ m ∈ P) :
    trOn P (-φ) = - trOn P φ := by
  rw [trOn_eq h, trOn_eq (φ := -φ) (fun m hm => P.neg_mem (h m hm)), ← map_neg]
  congr 1

/-- The trace on a subspace stable under finitely many endomorphisms commutes with their sum. -/
theorem trOn_sum {κ : Type*} (s : Finset κ) {P : Submodule ℂ M} {φ : κ → Module.End ℂ M}
    (h : ∀ k ∈ s, ∀ m ∈ P, φ k m ∈ P) : trOn P (∑ k ∈ s, φ k) = ∑ k ∈ s, trOn P (φ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, trOn_eq (φ := 0) (fun m _ => P.zero_mem)]
    have : (0 : Module.End ℂ M).restrict (fun m (_ : m ∈ P) => P.zero_mem) = 0 := rfl
    rw [this, map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, trOn_add (h a (Finset.mem_insert_self _ _)),
      ih fun k hk => h k (Finset.mem_insert_of_mem hk)]
    intro m hm
    rw [LinearMap.sum_apply]
    exact P.sum_mem fun k hk => h k (Finset.mem_insert_of_mem hk) m hm

/-- An endomorphism acting on a subspace by `c` has trace `c` times the dimension there. -/
theorem trOn_scalar [FiniteDimensional ℂ M] {P : Submodule ℂ M} {φ : Module.End ℂ M} {c : ℂ}
    (h : ∀ m ∈ P, φ m = c • m) : trOn P φ = c * finrank ℂ P := by
  have h' : ∀ m ∈ P, φ m ∈ P := fun m hm => by rw [h m hm]; exact P.smul_mem c hm
  rw [trOn_eq h']
  have : φ.restrict h' = c • LinearMap.id := by
    ext m
    simp [h m.1 m.2]
  rw [this, map_smul, LinearMap.trace_id, smul_eq_mul]

/-- The trace on a subspace of dimension `0` is zero. -/
theorem trOn_bot [FiniteDimensional ℂ M] (φ : Module.End ℂ M) {P : Submodule ℂ M}
    (hP : finrank ℂ P = 0) : trOn P φ = 0 := by
  have hP' : P = ⊥ := Submodule.finrank_eq_zero.1 hP
  have h : ∀ m ∈ P, φ m = (0 : ℂ) • m := fun m hm => by
    rw [hP'] at hm
    rw [(Submodule.mem_bot ℂ).1 hm]; simp
  rw [trOn_scalar h, zero_mul]

private theorem trOn_swap [FiniteDimensional ℂ M] {P P' : Submodule ℂ M} {f g : Module.End ℂ M}
    (hf : ∀ m ∈ P, f m ∈ P') (hg : ∀ m ∈ P', g m ∈ P) : trOn P (g * f) = trOn P' (f * g) := by
  rw [trOn_eq (φ := g * f) (fun m hm => hg _ (hf m hm)),
    trOn_eq (φ := f * g) (fun m hm => hf _ (hg m hm))]
  exact LinearMap.trace_comp_comm' (f.restrict hf) (g.restrict hg)

end TraceOn

section Trace
variable {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
variable {ρ : Module.End ℂ Ad →ₗ⁅ℂ⁆ Module.End ℂ M} (hρ : FactorsThroughAd ρ) (N : Submodule U M)

/-- The weight space of the weight `x` in a submodule. -/
noncomputable def W (x : Q) : Submodule ℂ M := N.restrictScalars ℂ ⊓ T.wt M x

/-- The dimension of a weight space of a submodule. -/
noncomputable def dW (x : Q) : ℕ := finrank ℂ (W N x)

include hρ

/-- The operator of a root `a` maps the weight space of `x` in a submodule to that of `x + a`. -/
theorem X_W {a : Q} (ha : IsRoot a) {x : Q} : ∀ m ∈ W N x, ρ (X a) m ∈ W N (x + a) :=
  fun _ hm => ⟨hρ.X_stable N ha hm.1, hρ.X_mem hm.2 ha⟩

private theorem X_W' {a : Q} (ha : IsRoot a) {x : Q} : ∀ m ∈ W N (x + a), ρ (X (-a)) m ∈ W N x := by
  intro m hm
  have := X_W hρ N ha.neg m hm
  rwa [add_neg_cancel_right] at this

variable [FiniteDimensional ℂ M]

/-- For a root `a`, `X a * X (-a)` has the trace of `X (-a) * X a` minus `ip a x * dW N x` at
`x`. -/
theorem trOn_X_neg {a : Q} (ha : IsRoot a) (x : Q) :
    trOn (W N x) (ρ (X a) * ρ (X (-a))) =
      trOn (W N x) (ρ (X (-a)) * ρ (X a)) - ip a x * dW N x := by
  have h1 := rho_X_X_neg ρ ha
  rw [sub_eq_iff_eq_add] at h1
  have h2 : ∀ m ∈ W N x, (-ρ (K (vec a))) m = (-(ip a x : ℂ)) • m := fun m hm => by
    rw [LinearMap.neg_apply, hρ.K_smul hm.2, pr_vec, ip_comm, neg_smul]
  have h3 : ∀ m ∈ W N x, (ρ (X (-a)) * ρ (X a)) m ∈ W N x := fun m hm =>
    X_W' hρ N ha _ (X_W hρ N ha m hm)
  rw [h1, trOn_add (fun m hm => by rw [h2 m hm]; exact Submodule.smul_mem _ _ hm) h3,
    trOn_scalar h2, dW]
  ring

private theorem trOn_shift {a : Q} (ha : IsRoot a) (x : Q) :
    trOn (W N x) (ρ (X (-a)) * ρ (X a)) = trOn (W N (x + a)) (ρ (X a) * ρ (X (-a))) :=
  trOn_swap (X_W hρ N ha) (X_W' hρ N ha)

/-- The trace of `X a * X (-a)` at the weight `x` in terms of that at `x + n • a`. -/
theorem trOn_X_iter {a : Q} (ha : IsRoot a) (x : Q) (n : ℕ) :
    trOn (W N x) (ρ (X a) * ρ (X (-a))) =
      trOn (W N (x + (n : ℤ) • a)) (ρ (X a) * ρ (X (-a))) -
        ∑ k ∈ Finset.range n, ((ip a x + 2 * k : ℤ) : ℂ) * dW N (x + (k : ℤ) • a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, trOn_X_neg hρ N ha, trOn_shift hρ N ha]
    have e1 : x + (n : ℤ) • a + a = x + ((n + 1 : ℕ) : ℤ) • a := by push_cast; module
    have e2 : ip a (x + (n : ℤ) • a) = ip a x + 2 * n := by
      rw [ip_add_right, ip_zsmul_right, ha.ip_self]; ring
    rw [e1, e2]
    ring

end Trace

end MathlibExt.Algebra.Lie.E8TensorSquare

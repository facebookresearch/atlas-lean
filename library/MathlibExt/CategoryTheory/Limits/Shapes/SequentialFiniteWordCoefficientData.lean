/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordIntertwiner
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Short exact coefficient rows for a finite-word relation

Let \(R\) be a ring and let \(M_\bullet,N_\bullet\) be actual short exact
sequences of \(R\)-modules. An endomorphism \(t\) of the first sequence and a
finite word \(w_i:N_\bullet\to M_\bullet\) give three compatible relations
\[
\rho_j(m,n)=(1-t_j^d)m-\sum_{i<d}t_j^iw_{i,j}(n).
\]
The source row is the short exact sequence of actual pairs \(M_j\times N_j\).
The relation is a morphism from that row to \(M_\bullet\), using the original
coefficient squares. These constructions need no zero-limit hypothesis.

The ring universe and the module-carrier universe are independent. The period
is positive only where the original cyclic finite-word map is used.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.FiniteExact

/-- **Actual short exact finite-word coefficient data.** Let \(R\) be a ring.
The rows \(M_\bullet,N_\bullet\) are short exact sequences in one chosen
\(R\)-module universe, \(t\) is an endomorphism of \(M_\bullet\), and the word
has length \(d\). Every word letter is a morphism of the two rows:
\[
t_jM_{j,j+1}=M_{j,j+1}t_{j+1},\qquad
w_{i,j}M_{j,j+1}=N_{j,j+1}w_{i,j+1}.
\]
No positivity or homogeneous-limit vanishing is part of these data.

Source: derived here. -/
structure CoefficientSequence (R : Type uR) [Ring R] (d : ℕ) where
  M : ShortComplex (ModuleCat.{vM} R)
  N : ShortComplex (ModuleCat.{vM} R)
  hM : M.ShortExact
  hN : N.ShortExact
  t : M ⟶ M
  w : Fin d → (N ⟶ M)

variable {R : Type uR} [Ring R] {d : ℕ}
  (D : CoefficientSequence.{uR, vM} R d)

/-- **The source pair row.** For the short exact coefficient data \(D\),
use the original pairs and componentwise coefficient maps:
\[
M_1\times N_1\longrightarrow M_2\times N_2\longrightarrow M_3\times N_3.
\]
The two composites are zero because the original two rows are complexes.

Source: derived here. -/
def pairRow : ShortComplex (ModuleCat.{vM} R) :=
  ShortComplex.mk (PeriodTwo.pairMap D.M.f D.N.f)
    (PeriodTwo.pairMap D.M.g D.N.g) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change ((D.M.f ≫ D.M.g).hom x.1, (D.N.f ≫ D.N.g).hom x.2) = (0, 0)
      rw [D.M.zero, D.N.zero]
      rfl)

/-- **The actual pair row is short exact.** If both coefficient rows in \(D\)
are short exact, the displayed pair row is short exact in \(R\)-modules:
\[
0\to M_1\times N_1\to M_2\times N_2\to M_3\times N_3\to0.
\]
Surjectivity and kernel lifting are proved component by component, with no
flatness or choice of a splitting.

Source: derived here. -/
theorem pairRow_shortExact : D.pairRow.ShortExact := by
  have hex : D.pairRow.Exact := by
    apply (ShortComplex.moduleCat_exact_iff D.pairRow).2
    intro x hx
    change (D.M.g.hom x.1, D.N.g.hom x.2) = (0, 0) at hx
    obtain ⟨m, hm⟩ := (ShortComplex.moduleCat_exact_iff D.M).1 D.hM.exact
      x.1 (congrArg Prod.fst hx)
    obtain ⟨n, hn⟩ := (ShortComplex.moduleCat_exact_iff D.N).1 D.hN.exact
      x.2 (congrArg Prod.snd hx)
    refine ⟨(m, n), ?_⟩
    change (D.M.f.hom m, D.N.f.hom n) = x
    exact Prod.ext hm hn
  have hinj : Function.Injective D.pairRow.f := by
    intro x y h
    change (D.M.f.hom x.1, D.N.f.hom x.2) =
      (D.M.f.hom y.1, D.N.f.hom y.2) at h
    exact Prod.ext (D.hM.moduleCat_injective_f (congrArg Prod.fst h))
      (D.hN.moduleCat_injective_f (congrArg Prod.snd h))
  have hsurj : Function.Surjective D.pairRow.g := by
    intro z
    obtain ⟨m, hm⟩ := D.hM.moduleCat_surjective_g z.1
    obtain ⟨n, hn⟩ := D.hN.moduleCat_surjective_g z.2
    exact ⟨(m, n), Prod.ext hm hn⟩
  exact ShortComplex.ShortExact.mk' hex
    ((ModuleCat.mono_iff_injective _).2 hinj)
    ((ModuleCat.epi_iff_surjective _).2 hsurj)

/-- **The first finite relation.** For \(D\), the first relation uses the
original first endomorphism and first components of its finite word:
\[
\rho_1:M_1\times N_1\to M_1,\qquad
\rho_1(m,n)=(1-t_1^d)m-\sum_{i<d}t_1^iw_{i,1}(n).
\]
This map is defined even for \(d=0\).

Source: derived here. -/
abbrev relation₁ :=
  finiteRelation D.M.X₁ D.N.X₁ D.t.τ₁ d (fun i => (D.w i).τ₁)

/-- **The middle finite relation.** For \(D\), use the original middle
coefficient modules and the middle components of all word letters:
\[
\rho_2:M_2\times N_2\to M_2,\qquad
\rho_2(m,n)=(1-t_2^d)m-\sum_{i<d}t_2^iw_{i,2}(n).
\]
No hypothesis about its kernel or cokernel is assumed.

Source: derived here. -/
abbrev relation₂ :=
  finiteRelation D.M.X₂ D.N.X₂ D.t.τ₂ d (fun i => (D.w i).τ₂)

/-- **The last finite relation.** For \(D\), use its last coefficient
modules, last endomorphism and last word components:
\[
\rho_3:M_3\times N_3\to M_3,\qquad
\rho_3(m,n)=(1-t_3^d)m-\sum_{i<d}t_3^iw_{i,3}(n).
\]
The modules remain in the original chosen carrier universe.

Source: derived here. -/
abbrev relation₃ :=
  finiteRelation D.M.X₃ D.N.X₃ D.t.τ₃ d (fun i => (D.w i).τ₃)

/-- **The finite relations form a morphism of the actual coefficient rows.**
Let \(D\) be the displayed short exact data and suppose \(d>0\). The original
intertwining squares give
\[
\rho:P_\bullet\to M_\bullet,\qquad
\rho_1M.f=P.f\rho_2,\quad \rho_2M.g=P.g\rho_3.
\]
Here \(P_\bullet\) is the actual pair row. This supplies the native snake
lemma with a concrete morphism, rather than an assumed boundary map.

Source: derived here. -/
def relationMap (hd : 0 < d) : D.pairRow ⟶ D.M where
  τ₁ := D.relation₁
  τ₂ := D.relation₂
  τ₃ := D.relation₃
  comm₁₂ := (finiteRelation_naturality D.t.τ₁ D.t.τ₂ d hd
    (fun i => (D.w i).τ₁) (fun i => (D.w i).τ₂)
    D.M.f D.N.f D.t.comm₁₂ (fun i => (D.w i).comm₁₂)).symm
  comm₂₃ := (finiteRelation_naturality D.t.τ₂ D.t.τ₃ d hd
    (fun i => (D.w i).τ₂) (fun i => (D.w i).τ₃)
    D.M.g D.N.g D.t.comm₂₃ (fun i => (D.w i).comm₂₃)).symm

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact

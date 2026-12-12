/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.CategoryTheory.Abelian.Refinements
public import MathlibExt.Algebra.Homology.ExactSequence

/-!
# The exact braid lemma

An exact braid in an abelian category consists of overlapping chains
`A → P → B₁ → A₁ → P₁ → B₂`,
`X → Q → B₁ → X₁ → Q₁ → B₂`, and
`A → X → R → A₁ → X₁`, with their specified exact interior terms
and commuting comparison maps `P → Q`, `Q → R`, `P₁ → Q₁`.
Its diagonal `P → Q → R → P₁ → Q₁` is exact, with the third map
factoring through `R → A₁ → P₁`.

The classical braid lemma is due to C. T. C. Wall, *On the exactness of interlocking
sequences*, L'Enseignement Mathématique 12 (1966), 95–100. Avocado authored this
formalization, using the abelian refinement lemmas of Joël Riou in
`Mathlib.CategoryTheory.Abelian.Refinements`.
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory.Limits
open CategoryTheory.Preadditive

universe v u

/-- In an abelian category `C`, exact-braid data consists of chains
`A → P → B₁ → A₁ → P₁ → B₂`, `X → Q → B₁ → X₁ → Q₁ → B₂`, and
`A → X → R → A₁ → X₁`. They are exact respectively at `B₁,A₁,P₁`,
at `Q,B₁,X₁`, and at `X,R,A₁`.

The comparison maps `pQ : P → Q`, `qR : Q → R`, and `pQ₁ : P₁ → Q₁`
satisfy `pQ ≫ qR = 0` and these seven equations:

* `aP ≫ pQ = ax ≫ xQ`;
* `pQ ≫ qB = pB`;
* `xQ ≫ qR = xR`;
* `qR ≫ rA = qB ≫ bA`;
* `bA ≫ aX = bX`;
* `aP₁ ≫ pQ₁ = aX ≫ xQ₁`;
* `pQ₁ ≫ qB₂ = pB₂`. -/
structure ExactBraid (C : Type u) [Category.{v} C] [Abelian C] where
  A : C
  X : C
  P : C
  Q : C
  R : C
  B₁ : C
  A₁ : C
  X₁ : C
  P₁ : C
  Q₁ : C
  B₂ : C
  ax : A ⟶ X
  aP : A ⟶ P
  pB : P ⟶ B₁
  bA : B₁ ⟶ A₁
  aP₁ : A₁ ⟶ P₁
  pB₂ : P₁ ⟶ B₂
  xQ : X ⟶ Q
  qB : Q ⟶ B₁
  bX : B₁ ⟶ X₁
  xQ₁ : X₁ ⟶ Q₁
  qB₂ : Q₁ ⟶ B₂
  xR : X ⟶ R
  rA : R ⟶ A₁
  aX : A₁ ⟶ X₁
  pQ : P ⟶ Q
  qR : Q ⟶ R
  pQ₁ : P₁ ⟶ Q₁
  z_pB_bA : pB ≫ bA = 0
  z_xQ_qB : xQ ≫ qB = 0
  z_ax_xR : ax ≫ xR = 0
  z_bA_aP₁ : bA ≫ aP₁ = 0
  z_qB_bX : qB ≫ bX = 0
  z_xR_rA : xR ≫ rA = 0
  z_rA_aX : rA ≫ aX = 0
  z_aP₁_pB₂ : aP₁ ≫ pB₂ = 0
  z_bX_xQ₁ : bX ≫ xQ₁ = 0
  hABB : (ShortComplex.mk pB bA z_pB_bA).Exact
  hXBQ : (ShortComplex.mk xQ qB z_xQ_qB).Exact
  hXA₀ : (ShortComplex.mk ax xR z_ax_xR).Exact
  hABA : (ShortComplex.mk bA aP₁ z_bA_aP₁).Exact
  hXBB : (ShortComplex.mk qB bX z_qB_bX).Exact
  hXAR : (ShortComplex.mk xR rA z_xR_rA).Exact
  hXAA : (ShortComplex.mk rA aX z_rA_aX).Exact
  hABP₁ : (ShortComplex.mk aP₁ pB₂ z_aP₁_pB₂).Exact
  hXBX : (ShortComplex.mk bX xQ₁ z_bX_xQ₁).Exact
  comm_aP : aP ≫ pQ = ax ≫ xQ
  comm_pB : pQ ≫ qB = pB
  comm_xR : xQ ≫ qR = xR
  comm_rA : qR ≫ rA = qB ≫ bA
  comm_bX : bA ≫ aX = bX
  comm_aP₁ : aP₁ ≫ pQ₁ = aX ≫ xQ₁
  comm_pB₂ : pQ₁ ≫ qB₂ = pB₂
  zero_pq : pQ ≫ qR = 0

namespace ExactBraid

variable {C : Type u} [Category.{v} C] [Abelian C] (S : ExactBraid C)

/-- In an abelian category `C`, let `g : X ⟶ M` and `k : M ⟶ K` satisfy `g ≫ k = 0`
and form an exact short complex. If `a : W ⟶ M`, `u : W ⟶ U`, and `f : U ⟶ M`
satisfy `a ≫ k = u ≫ f ≫ k`, there are an epimorphism `π : W' ⟶ W` and a morphism
`x : W' ⟶ X` such that `π ≫ a = π ≫ u ≫ f + x ≫ g`. -/
private lemma exists_eq_add_of_comp_eq {X M K W U : C} {g : X ⟶ M} {k : M ⟶ K}
    {w : g ≫ k = 0} (hS : (ShortComplex.mk g k w).Exact) (a : W ⟶ M) (u : W ⟶ U)
    (f : U ⟶ M) (h : a ≫ k = u ≫ f ≫ k) :
    ∃ (W' : C) (π : W' ⟶ W) (_ : Epi π) (x : W' ⟶ X), π ≫ a = π ≫ u ≫ f + x ≫ g := by
  obtain ⟨W', π, hπ, x, hx⟩ := hS.exact_up_to_refinements (a - u ≫ f)
    (by rw [Preadditive.sub_comp, Category.assoc, h, sub_self])
  exact ⟨W', π, hπ, x, by rw [← sub_eq_iff_eq_add', ← Preadditive.comp_sub, hx]⟩

private lemma exact_Q :
    (ShortComplex.mk S.pQ S.qR S.zero_pq).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro Z y hy
  have h_yqB_bA : (y ≫ S.qB) ≫ S.bA = 0 := by
    calc
      (y ≫ S.qB) ≫ S.bA = y ≫ (S.qB ≫ S.bA) := by rw [Category.assoc]
      _ = y ≫ (S.qR ≫ S.rA) := by rw [← S.comm_rA]
      _ = (y ≫ S.qR) ≫ S.rA := by rw [← Category.assoc]
      _ = (0 : Z ⟶ S.R) ≫ S.rA := by rw [hy]
      _ = 0 := by simp
  obtain ⟨Z₁, π₁, _, p, hp⟩ := S.hABB.exact_up_to_refinements (y ≫ S.qB) h_yqB_bA
  obtain ⟨Z₂, π₂, _, x, hx⟩ := exists_eq_add_of_comp_eq S.hXBQ (π₁ ≫ y) p S.pQ
    (by rw [Category.assoc, hp, S.comm_pB])
  have h_xR : x ≫ S.xR = 0 := by
    simpa [hy, S.zero_pq, S.comm_xR] using (hx =≫ S.qR).symm
  obtain ⟨Z₃, π₃, _, a, ha⟩ := S.hXA₀.exact_up_to_refinements x h_xR
  refine ⟨Z₃, π₃ ≫ π₂ ≫ π₁, inferInstance, π₃ ≫ π₂ ≫ p + a ≫ S.aP, ?_⟩
  calc
    (π₃ ≫ π₂ ≫ π₁) ≫ y = π₃ ≫ π₂ ≫ p ≫ S.pQ + (π₃ ≫ x) ≫ S.xQ := by
      simp [hx]
    _ = (π₃ ≫ π₂ ≫ p + a ≫ S.aP) ≫ S.pQ := by
      simp [ha, S.comm_aP]

private lemma exact_R :
    (ShortComplex.mk S.qR (S.rA ≫ S.aP₁) (by
      rw [← Category.assoc, S.comm_rA, Category.assoc,
        S.z_bA_aP₁, comp_zero])).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro Z y hy
  have hy' : (y ≫ S.rA) ≫ S.aP₁ = 0 := by
    rw [Category.assoc, hy]
  obtain ⟨Z₁, π₁, _, b, hb⟩ := S.hABA.exact_up_to_refinements (y ≫ S.rA) hy'
  have hbX : b ≫ S.bX = 0 := by
    calc
      b ≫ S.bX = b ≫ (S.bA ≫ S.aX) := by rw [← S.comm_bX]
      _ = (b ≫ S.bA) ≫ S.aX := by rw [Category.assoc]
      _ = (π₁ ≫ (y ≫ S.rA)) ≫ S.aX := by rw [← hb]
      _ = π₁ ≫ (y ≫ (S.rA ≫ S.aX)) := by simp only [Category.assoc]
      _ = 0 := by rw [S.z_rA_aX, comp_zero, comp_zero]
  obtain ⟨Z₂, π₂, _, q, hq⟩ := S.hXBB.exact_up_to_refinements b hbX
  obtain ⟨Z₃, π₃, _, x, hx⟩ := exists_eq_add_of_comp_eq S.hXAR (π₂ ≫ π₁ ≫ y) q S.qR
    (by simp [S.comm_rA, hb, reassoc_of% hq])
  refine ⟨Z₃, π₃ ≫ π₂ ≫ π₁, inferInstance, π₃ ≫ q + x ≫ S.xQ, ?_⟩
  simp [hx, S.comm_xR]

private lemma exact_P₁ :
    (ShortComplex.mk (S.rA ≫ S.aP₁) S.pQ₁ (by
      rw [Category.assoc, S.comm_aP₁, ← Category.assoc,
        S.z_rA_aX, zero_comp])).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro Z y hy
  have h_y_pB₂ : y ≫ S.pB₂ = 0 := by
    calc
      y ≫ S.pB₂ = y ≫ (S.pQ₁ ≫ S.qB₂) := by rw [← S.comm_pB₂]
      _ = (y ≫ S.pQ₁) ≫ S.qB₂ := by rw [← Category.assoc]
      _ = (0 : Z ⟶ S.Q₁) ≫ S.qB₂ := by rw [hy]
      _ = 0 := by simp
  obtain ⟨Z₁, π₁, _, a, ha⟩ := S.hABP₁.exact_up_to_refinements y h_y_pB₂
  have h_aX : (a ≫ S.aX) ≫ S.xQ₁ = 0 := by
    calc
      (a ≫ S.aX) ≫ S.xQ₁ = a ≫ (S.aX ≫ S.xQ₁) := by rw [Category.assoc]
      _ = a ≫ (S.aP₁ ≫ S.pQ₁) := by rw [← S.comm_aP₁]
      _ = (a ≫ S.aP₁) ≫ S.pQ₁ := by rw [← Category.assoc]
      _ = (π₁ ≫ y) ≫ S.pQ₁ := by rw [← ha]
      _ = π₁ ≫ (y ≫ S.pQ₁) := by rw [Category.assoc]
      _ = 0 := by rw [hy, comp_zero]
  obtain ⟨Z₂, π₂, _, b, hb⟩ := S.hXBX.exact_up_to_refinements (a ≫ S.aX) h_aX
  obtain ⟨Z₃, π₃, _, r, hr⟩ := exists_eq_add_of_comp_eq S.hXAA (π₂ ≫ a) b S.bA
    (by rw [Category.assoc, hb, S.comm_bX])
  refine ⟨Z₃, π₃ ≫ π₂ ≫ π₁, inferInstance, r, ?_⟩
  calc
    (π₃ ≫ π₂ ≫ π₁) ≫ y = (π₃ ≫ π₂ ≫ a) ≫ S.aP₁ := by simp [ha]
    _ = (π₃ ≫ b ≫ S.bA + r ≫ S.rA) ≫ S.aP₁ := by rw [hr]
    _ = r ≫ S.rA ≫ S.aP₁ := by simp [S.z_bA_aP₁]

/-- For an exact braid `S` in an abelian category `C`, the diagonal
sequence `P → Q → R → P₁ → Q₁`, with maps `pQ`, `qR`,
`rA ≫ aP₁`, and `pQ₁`, is exact at its three interior objects. -/
theorem exact :
    (ComposableArrows.mk₄ S.pQ S.qR (S.rA ≫ S.aP₁) S.pQ₁).Exact :=
  ComposableArrows.exact_of_δ₀ S.exact_Q.exact_toComposableArrows
    (ComposableArrows.exact_of_δ₀ S.exact_R.exact_toComposableArrows
      S.exact_P₁.exact_toComposableArrows)

end ExactBraid

end CategoryTheory

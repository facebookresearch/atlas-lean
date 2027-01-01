/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PushoutI
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.CentralizerBlocks.CosetTree
import MathlibExt.GroupTheory.CentralizerBlocks.Line

/-!
# Elements of finite order in amalgamated products and in free products

An amalgamated product of two groups acts on the tree of cosets of its two factors. The stabilizers
of the vertices are the conjugates of the factors, and the action does not exchange the two kinds of
vertices. An element without a fixed vertex translates a line of the tree, so it has infinite order.
A free product of two groups is a retract of an amalgamated product over the trivial group.
-/

open Monoid MathlibExt.GroupTheory.CentralizerBlocks

/-- **Elements of finite order in an amalgamated product.** Let $A$ and $B$ be groups with injective
homomorphisms from a group $D$. Every element of finite order in the amalgamated product $A *_D B$
is conjugate to the image of an element of $A$ or of $B$. The two factors are indexed by `Bool`.

See also Jean-Pierre Serre, Trees, Springer Monographs in Mathematics, Springer (2003) (not read;
unverified). This formalization makes no claim of independence or priority. -/
public theorem Monoid.PushoutI.exists_isConj_of_isOfFinOrder {D : Type*} [Group D]
    {G : Bool → Type*} [∀ i, Group (G i)] {φ : ∀ i, D →* G i} (hφ : ∀ i, Function.Injective (φ i))
    {g : PushoutI φ} (hg : IsOfFinOrder g) : ∃ i, ∃ x : G i, IsConj (PushoutI.of i x) g := by
  have ht := CosetTree.isTree hφ
  by_contra! h
  have hfix (v : CosetTree.Vertex φ) : g • v ≠ v := fun hv => by
    obtain ⟨i, v⟩ := v
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective v
    obtain ⟨y, hy⟩ := CosetTree.fixes_point.mp hv
    exact h i y (isConj_iff.mpr ⟨x, by rw [hy]; group⟩)
  obtain ⟨u⟩ := Line.exists_of_moves ht (fun a _ _ => CosetTree.smul_adj a) hfix fun v hv =>
    hv.1 rfl
  obtain ⟨n, hn, hgn⟩ := hg.exists_pow_eq_one
  have hu (n : ℕ) : g ^ n • u.v 0 = u.v (n * u.k) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, u.period, Nat.cast_succ, add_mul, one_mul]
  have h1 := u.iso ht (n * u.k) 0
  rw [← hu, hgn, one_smul, SimpleGraph.dist_self, Nat.cast_zero, sub_zero, eq_comm,
    abs_eq_zero] at h1
  exact (mul_pos (Int.natCast_pos.mpr hn) u.pos).ne' h1

open Monoid.Coprod in
/-- **Elements of finite order in a free product.** Let $G$ and $H$ be groups. An element of the
free product $G * H$ has finite order if and only if it is conjugate to the image of an element of
finite order of $G$ or of $H$. The usual statement is for nontrivial $G$ and $H$; here they are
arbitrary.

See also Allen Hatcher, Algebraic Topology, Chapter 1, Cambridge University Press (2002) (not read;
unverified). This formalization makes no claim of independence or priority. -/
public theorem Monoid.Coprod.isOfFinOrder_iff {G H : Type*} [Group G] [Group H]
    {z : Monoid.Coprod G H} :
    IsOfFinOrder z ↔ (∃ g : G, IsOfFinOrder g ∧ IsConj (inl g) z) ∨
      ∃ h : H, IsOfFinOrder h ∧ IsConj (inr h) z := by
  refine ⟨fun hz => ?_, ?_⟩
  · -- `G * H` is a retract of the free product of two copies of `G × H`.
    let φ : ∀ _ : Bool, Unit →* G × H := fun _ => 1
    let f : Monoid.Coprod G H →* PushoutI φ :=
      lift ((PushoutI.of true).comp (.inl G H)) ((PushoutI.of false).comp (.inr G H))
    let k : PushoutI φ →* Monoid.Coprod G H := PushoutI.lift
      (fun b => if b then inl.comp (.fst G H) else inr.comp (.snd G H)) 1 fun i => by
        ext; simp [φ]
    have hk : k.comp f = .id _ := by ext <;> simp [f, k]
    obtain ⟨i, x, hx⟩ := PushoutI.exists_isConj_of_isOfFinOrder (φ := φ)
      (fun _ => Function.injective_of_subsingleton _) (f.isOfFinOrder hz)
    have h1 := k.map_isConj hx
    rw [show k (f z) = z from DFunLike.congr_fun hk z] at h1
    cases i
    · have h2 : IsConj (inr x.2) z := by simpa [k] using h1
      exact .inr ⟨x.2, inr_injective.isOfFinOrder_iff.mp (h2.symm.isOfFinOrder hz), h2⟩
    · have h2 : IsConj (inl x.1) z := by simpa [k] using h1
      exact .inl ⟨x.1, inl_injective.isOfFinOrder_iff.mp (h2.symm.isOfFinOrder hz), h2⟩
  · rintro (⟨g, hg, h⟩ | ⟨g, hg, h⟩)
    · exact h.isOfFinOrder ((inl : G →* Monoid.Coprod G H).isOfFinOrder hg)
    · exact h.isOfFinOrder ((inr : H →* Monoid.Coprod G H).isOfFinOrder hg)

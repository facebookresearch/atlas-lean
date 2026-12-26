/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Logic.Equiv.Fintype
import MathlibExt.GroupTheory.FreeGroup.Hopfian

/-!
# Finitely generated free-by-cyclic groups are finitely presented and coherent

Use a lift `t` of a cyclic generator and a finitely generated subgroup `A` of the free kernel.
Write `φ` for conjugation by `t`. The base of the presentation is the finitely generated free
subgroup `B = A ⊔ φ(A)`. Choose `A` using `CyclicFreeKernel.exists_invariant_graph`, so that
imposing the conjugation relations on `A` accounts for all relations between translates.
One power relation handles finite quotients, and becomes trivial for infinite quotients.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.8
(G. Baumslag) (not read; unverified). UnsolvedMath record UM-00700219 (`KOU-4.8`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

/-!
## Relative generators in a free group with an automorphism

For a finitely generated subgroup `A` of a free group and an automorphism `φ`, consider
how many generators we must add to `A` to generate `A ⊔ φ(A)`. At the minimum over
subgroups containing a fixed seed, these additional generators are free over `A`.
We prove this by folding a pair of finite diagrams. The important fold identifies two
vertices of the smaller diagram using an edge outside it.
-/

namespace CyclicFreeKernel

noncomputable section
open Subgroup IsFreeGroup

variable {F : Type} [Group F] [IsFreeGroup F]

/- Edges carry positive letters. Traversing one backwards reads the inverse letter.
Multiplication acts on the left, so the last step gives the leftmost factor. We index edges
by both endpoints and the letter: loops and parallel edges are allowed, but copies of the
same triple need not be counted twice, since we only seek an upper bound on generators. -/
private structure Edge (F : Type) [Group F] [IsFreeGroup F] where
  src : ℕ
  letter : Generators F
  dst : ℕ

private instance instDecidableEqEdge : DecidableEq (Edge F) := Classical.typeDecidableEq _

private abbrev Diagram (F : Type) [Group F] [IsFreeGroup F] := Finset (Edge F)

private def verts (E : Diagram F) : Finset ℕ := insert 0 (E.image Edge.src ∪ E.image Edge.dst)

private lemma root (E : Diagram F) : 0 ∈ verts E := Finset.mem_insert_self ..

variable {X E : Diagram F} {i j k : ℕ} {x y : F}

private lemma ends {e : Edge F} (h : e ∈ E) : e.src ∈ verts E ∧ e.dst ∈ verts E :=
  ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)),
   Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))⟩

private lemma verts_insert (e : Edge F) (E : Diagram F) :
    verts (insert e E) = insert e.src (insert e.dst (verts E)) := by
  ext v
  simp only [verts, Finset.image_insert, Finset.mem_insert, Finset.mem_union]
  tauto

private inductive Walk (E : Diagram F) : ℕ → ℕ → F → Prop
  | refl (i : ℕ) : Walk E i i 1
  | edge (e : Edge F) : e ∈ E → Walk E e.src e.dst (of e.letter)
  | inv {i j : ℕ} {x : F} : Walk E i j x → Walk E j i x⁻¹
  | mul {i j k : ℕ} {x y : F} : Walk E j k y → Walk E i j x → Walk E i k (y * x)

private lemma Walk.mono (h : Walk X i j x) (hXE : X ⊆ E) : Walk E i j x := by
  induction h with
  | refl => exact .refl _
  | edge e he => exact .edge e (hXE he)
  | inv _ ih => exact ih.inv
  | mul _ _ ih ig => exact ih.mul ig

private def loops (E : Diagram F) : Subgroup F where
  carrier := {a | Walk E 0 0 a}
  one_mem' := .refl _
  mul_mem' := fun h g ↦ Walk.mul h g
  inv_mem' := fun h ↦ Walk.inv h

private lemma loops_mono (hXE : X ⊆ E) : loops X ≤ loops E :=
  fun _ h ↦ Walk.mono h hXE

private def Connected (E : Diagram F) : Prop := ∀ i ∈ verts E, ∃ x, Walk E 0 i x

private lemma Connected.paths (h : Connected E) :
    ∃ p : ℕ → F, p 0 = 1 ∧ ∀ i ∈ verts E, Walk E 0 i (p i) := by
  have h' (i : ℕ) : ∃ x : F, (i = 0 → x = 1) ∧ (i ∈ verts E → Walk E 0 i x) := by
    by_cases hi : i = 0
    · subst i; exact ⟨1, fun _ ↦ rfl, fun _ ↦ .refl _⟩
    by_cases hm : i ∈ verts E
    · obtain ⟨x, hx⟩ := h i hm
      exact ⟨x, by simp [hi], fun _ ↦ hx⟩
    exact ⟨1, by simp, by simp [hm]⟩
  choose p hp hq using h'
  exact ⟨p, hp 0 rfl, hq⟩

private def defect (p : ℕ → F) (e : Edge F) : F := (p e.dst)⁻¹ * of e.letter * p e.src

private lemma defect_mem {p : ℕ → F} (hp : ∀ i ∈ verts E, Walk E 0 i (p i))
    {e : Edge F} (he : e ∈ E) : defect p e ∈ loops E :=
  ((hp _ (ends he).2).inv.mul (.edge e he)).mul (hp _ (ends he).1)

private lemma bound (p : ℕ → F) (hp : p 0 = 1) (H : Subgroup F)
    (he : ∀ e ∈ E, defect p e ∈ H) : loops E ≤ H := by
  have aux {i j : ℕ} {x : F} (h : Walk E i j x) : (p j)⁻¹ * x * p i ∈ H := by
    induction h with
    | refl => simp
    | edge e h => exact he e h
    | inv _ ih => simpa [mul_assoc] using H.inv_mem ih
    | mul _ _ ih ig => simpa [mul_assoc] using H.mul_mem ih ig
  intro x hx
  simpa [hp] using aux hx

/- Adding a leaf creates no new loops. -/
private lemma leaf (h : Connected E) (e : Edge F)
    (he : e.src ∈ verts E ∧ e.dst ∉ verts E ∨ e.dst ∈ verts E ∧ e.src ∉ verts E) :
    Connected (insert e E) ∧ loops (insert e E) = loops E ∧
      (verts (insert e E)).card = (verts E).card + 1 := by
  obtain ⟨p, hp, hw⟩ := h.paths
  have hsub := Finset.subset_insert e E
  have step := Walk.edge e (Finset.mem_insert_self e E)
  have aux : ∃ q : ℕ → F, (∀ i ∈ verts E, q i = p i) ∧ defect q e = 1 ∧
      (∀ i ∈ verts (insert e E), ∃ x, Walk (insert e E) 0 i x) ∧
      (verts (insert e E)).card = (verts E).card + 1 := by
    rw [verts_insert]
    have old (i) (hi : i ∈ verts E) := (hw i hi).mono hsub
    rcases he with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · have hn : e.src ≠ e.dst := fun eq ↦ ht (eq ▸ hs)
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hs)]
      refine ⟨Function.update p e.dst (of e.letter * p e.src),
        fun i hi ↦ Function.update_of_ne (show i ≠ e.dst from fun eq ↦ ht (eq ▸ hi)) ..,
        by simp [defect, hn, mul_assoc], ?_, Finset.card_insert_of_notMem ht⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨_, step.mul (old _ hs)⟩
      exact ⟨_, old i hi⟩
    · have hn : e.dst ≠ e.src := fun eq ↦ hs (eq ▸ ht)
      rw [Finset.insert_eq_of_mem ht]
      refine ⟨Function.update p e.src ((of e.letter)⁻¹ * p e.dst),
        fun i hi ↦ Function.update_of_ne (show i ≠ e.src from fun eq ↦ hs (eq ▸ hi)) ..,
        by simp [defect, hn, mul_assoc], ?_, Finset.card_insert_of_notMem hs⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨_, step.inv.mul (old _ ht)⟩
      exact ⟨_, old i hi⟩
  obtain ⟨q, hq, hd, hc, hn⟩ := aux
  refine ⟨hc, le_antisymm (bound q ((hq _ (root E)).trans hp) _ ?_) (loops_mono hsub), hn⟩
  intro d h
  rcases Finset.mem_insert.mp h with rfl | h
  · rw [hd]; exact one_mem _
  rw [defect, hq _ (ends h).1, hq _ (ends h).2]
  exact defect_mem hw h

/- Identifying vertices adds just the loop formed by their two root paths. -/
private def relabel (r : ℕ → ℕ) (e : Edge F) : Edge F := ⟨r e.src, e.letter, r e.dst⟩

private lemma Walk.relabelled (h : Walk E i j x) (r : ℕ → ℕ) :
    Walk (E.image (relabel r)) (r i) (r j) x := by
  induction h with
  | refl => exact .refl _
  | edge e he => exact .edge (relabel r e) (Finset.mem_image_of_mem _ he)
  | inv _ ih => exact ih.inv
  | mul _ _ ih ig => exact ih.mul ig

private lemma verts_image {r : ℕ → ℕ} (hr : r 0 = 0) (E : Diagram F) :
    verts (E.image (relabel r)) = (verts E).image r := by
  simp only [verts, Finset.image_insert, Finset.image_union, Finset.image_image, hr]
  rfl

private lemma Connected.image (h : Connected E) {r : ℕ → ℕ} (hr : r 0 = 0) :
    Connected (E.image (relabel r)) := by
  intro i hi
  rw [verts_image hr] at hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨x, hx⟩ := h j hj
  exact ⟨x, by simpa only [hr] using hx.relabelled r⟩

private def pinch (v w i : ℕ) : ℕ := if i = v then w else i

private lemma fixed {v w : ℕ} (hv : v ∉ verts E) : E.image (relabel (pinch v w)) = E := by
  refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
  intro e he
  have hs : e.src ≠ v := fun eq ↦ hv (eq ▸ (ends he).1)
  have ht : e.dst ≠ v := fun eq ↦ hv (eq ▸ (ends he).2)
  simp [relabel, pinch, hs, ht]

private lemma shrink {v w : ℕ} (hv : v ∈ verts E) (hw : w ∈ verts E) (hne : v ≠ w)
    (hz : v ≠ 0) :
    (verts (E.image (relabel (pinch v w)))).card + 1 = (verts E).card := by
  have h0 : pinch v w 0 = 0 := by simp [pinch, hz.symm]
  have him : (verts E).image (pinch v w) = (verts E).erase v := by
    ext i
    rw [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hjv : j = v
      · simpa [pinch, hjv] using And.intro hne.symm hw
      simp [pinch, hjv, hj]
    · exact fun ⟨hi, hm⟩ ↦ ⟨i, hm, by simp [pinch, hi]⟩
  rw [verts_image h0, him, Finset.card_erase_add_one hv]

private lemma identify {v w : ℕ} (hc : Connected E) (hv : v ∈ verts E) (hw : w ∈ verts E)
    (hz : v ≠ 0) (hx : Walk E 0 v x) (hy : Walk E 0 w y) :
    loops (E.image (relabel (pinch v w))) = loops E ⊔ zpowers (y⁻¹ * x) := by
  let r := pinch v w
  have h0 : r 0 = 0 := by simp [r, pinch, hz.symm]
  have hr : r v = r w := by simp [r, pinch]
  obtain ⟨p, hp, ha⟩ := hc.paths
  let H := loops E ⊔ zpowers (y⁻¹ * x)
  have hj (i) (hi : i ∈ verts E) : (p (r i))⁻¹ * p i ∈ H := by
    by_cases h : i = v
    · subst i
      have h₁ : (p w)⁻¹ * y ∈ loops E := (ha _ hw).inv.mul hy
      have h₂ : x⁻¹ * p v ∈ loops E := hx.inv.mul (ha _ hv)
      have ht := H.mul_mem (H.mul_mem (mem_sup_left h₁)
        (mem_sup_right (mem_zpowers (y⁻¹ * x)))) (mem_sup_left h₂)
      simpa [r, pinch, mul_assoc] using ht
    simp [r, pinch, h]
  apply le_antisymm
  · apply bound p hp
    intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    have ht := H.mul_mem (H.mul_mem (hj _ (ends he).2) (mem_sup_left (defect_mem ha he)))
      (H.inv_mem (hj _ (ends he).1))
    simpa [defect, relabel, r, mul_assoc] using ht
  refine sup_le (fun a (h : Walk E 0 0 a) ↦ ?_) (zpowers_le.mpr ?_)
  · simpa only [h0] using! h.relabelled r
  · have h₁ := hx.relabelled r
    have h₂ := hy.relabelled r
    rw [hr] at h₁
    simpa only [h0] using! h₂.inv.mul h₁

/- Add a path using only new leaves. Its terminal vertex is fresh unless the path is empty. -/
private lemma grow (a : F) (hc : Connected X) (hi : i ∈ verts X) :
    ∃ (E : Diagram F) (j : ℕ), X ⊆ E ∧ Connected E ∧ loops E = loops X ∧ j ∈ verts E ∧
      (j = i ∨ j ∉ verts X) ∧ Walk E i j a ∧ E.card + (verts X).card ≤ X.card + (verts E).card := by
  have hall : a ∈ closure (Set.range (of : Generators F → F)) := by
    have h : closure (Set.range (of : Generators F → F)) = ⊤ := by
      rw [show (of : Generators F → F) = (mulEquiv F).toMonoidHom ∘ FreeGroup.of from rfl,
        Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of,
        map_top_of_surjective _ (mulEquiv F).surjective]
    rw [h]; trivial
  induction hall using closure_induction_left with
  | one => exact ⟨X, i, Finset.Subset.refl _, hc, rfl, hi, .inl rfl, .refl _, le_rfl⟩
  | mul_left b hb a _ ih | inv_mul_cancel b hb a _ ih =>
    obtain ⟨l, rfl⟩ := hb
    obtain ⟨E, j, hXE, hc, hl, hj, -, hw, hk⟩ := ih
    obtain ⟨k, hk'⟩ := (verts E ∪ verts X).exists_notMem
    simp only [Finset.mem_union, not_or] at hk'
    first
    | let e : Edge F := ⟨j, l, k⟩
      have ⟨hc', hl', hn⟩ := leaf hc e (.inl ⟨hj, hk'.1⟩)
      have he := Finset.mem_insert_self e E
      refine ⟨insert e E, k, hXE.trans (Finset.subset_insert ..), hc', hl'.trans hl,
        (ends he).2, .inr hk'.2, (Walk.edge e he).mul (hw.mono (Finset.subset_insert ..)), ?_⟩
      have := Finset.card_insert_le e E
      omega
    | let e : Edge F := ⟨k, l, j⟩
      have ⟨hc', hl', hn⟩ := leaf hc e (.inr ⟨hj, hk'.1⟩)
      have he := Finset.mem_insert_self e E
      refine ⟨insert e E, k, hXE.trans (Finset.subset_insert ..), hc', hl'.trans hl,
        (ends he).1, .inr hk'.2, (Walk.edge e he).inv.mul (hw.mono (Finset.subset_insert ..)), ?_⟩
      have := Finset.card_insert_le e E
      omega

private lemma attach (hc : Connected X) (S : Finset F) :
    ∃ E : Diagram F, X ⊆ E ∧ Connected E ∧ loops E = loops X ⊔ closure (S : Set F) ∧
      E.card + (verts X).card ≤ X.card + (verts E).card + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨X, Finset.Subset.refl _, hc, by simp, by simp⟩
  | @insert x S hxs ih =>
    obtain ⟨D, hXD, hd, hl, hk⟩ := ih
    obtain ⟨E, j, hDE, he, hle, hj, hj', hw, hn⟩ := grow x hd (root D)
    rw [Finset.card_insert_of_notMem hxs, Finset.coe_insert, ← Set.union_singleton,
      closure_union, ← zpowers_eq_closure, ← sup_assoc, ← hl, ← hle]
    rcases hj' with rfl | hj'
    · exact ⟨E, hXD.trans hDE, he, (sup_eq_left.mpr (zpowers_le.mpr hw)).symm, by omega⟩
    have hz : j ≠ 0 := fun eq ↦ hj' (eq.symm ▸ root D)
    have h0 : pinch j 0 0 = 0 := by simp [pinch]
    refine ⟨E.image (relabel (pinch j 0)), hXD.trans ?_, he.image h0, ?_, ?_⟩
    · exact (fixed (w := 0) hj') ▸ Finset.image_mono (f := relabel (pinch j 0)) hDE
    · simpa using identify he hj (root E) hz hw (.refl _)
    have := shrink hj (root E) hz hz
    have hcard := Finset.card_image_le (f := relabel (F := F) (pinch j 0)) (s := E)
    omega

private lemma diagram {A : Subgroup F} (ha : A.FG) :
    ∃ X : Diagram F, Connected X ∧ loops X = A := by
  obtain ⟨s, rfl, hs⟩ := A.fg_iff.mp ha
  obtain ⟨S, rfl⟩ := hs.exists_finset_coe
  have hc : Connected (∅ : Diagram F) := by
    intro i hi
    simp [verts] at hi
    exact ⟨1, hi.symm ▸ Walk.refl _⟩
  have hl : loops (∅ : Diagram F) = ⊥ := by
    exact bot_unique (bound (fun _ ↦ 1) rfl _ (by simp))
  obtain ⟨X, -, hx, he, -⟩ := attach hc S
  exact ⟨X, hx, by simpa [hl] using he⟩

/- Grow the smaller diagram into a spanning one, without changing its loops. -/
private lemma span {X : Diagram F} (hx : Connected X) (he : Connected E) (hs : X ⊆ E) :
    ∃ D : Diagram F, D ⊆ E ∧ Connected D ∧ loops D = loops X ∧ verts E ⊆ verts D ∧
      (E \ D).card + X.card + (verts E).card ≤ E.card + (verts X).card := by
  by_cases hv : verts E ⊆ verts X
  · refine ⟨X, hs, hx, rfl, hv, ?_⟩
    have := Finset.card_sdiff_add_card_eq_card hs
    have := Finset.card_le_card hv
    omega
  have hc : ∃ e ∈ E, e.src ∈ verts X ∧ e.dst ∉ verts X ∨ e.dst ∈ verts X ∧ e.src ∉ verts X := by
    by_contra! hn
    have hw {i j : ℕ} {x : F} (h : Walk E i j x) : i ∈ verts X ↔ j ∈ verts X := by
      induction h with
      | refl => rfl
      | edge e h => exact ⟨(hn e h).1, (hn e h).2⟩
      | mul _ _ ih ig => exact ig.trans ih
      | inv _ ih => exact ih.symm
    exact hv fun i hi ↦ (hw (he i hi).choose_spec).mp (root X)
  obtain ⟨e, hmem, hcross⟩ := hc
  have hn : e ∉ X := fun h ↦ hcross.elim (fun a ↦ a.2 (ends h).2) (fun a ↦ a.2 (ends h).1)
  have hsub := Finset.insert_subset hmem hs
  obtain ⟨hc, hl, hk⟩ := leaf hx e hcross
  obtain ⟨D, hd, hc', hl', hv', hk'⟩ := span hc he hsub
  refine ⟨D, hd, hc', hl'.trans hl, hv', ?_⟩
  rw [Finset.card_insert_of_notMem hn] at hk'
  omega
termination_by E.card - X.card
decreasing_by
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hn] at this ⊢
  omega

private def Folded (E : Diagram F) : Prop :=
  ∀ e ∈ E, ∀ d ∈ E, e.letter = d.letter → e.src = d.src ∨ e.dst = d.dst → e = d

private def FreeOver (A B : Subgroup F) (S : Finset F) : Prop :=
  ∀ ⦃Y : Type⦄ [Group Y] (f : A →* Y) (u : F → Y), ∃ g : B →* Y,
    (∀ a (ha : a ∈ A) (hb : a ∈ B), g ⟨a, hb⟩ = f ⟨a, ha⟩) ∧
    ∀ s ∈ S, ∀ hs : s ∈ B, g ⟨s, hs⟩ = u s

/- Complete each letter to a permutation, carrying arbitrary edge weights in a second
coordinate. The two injections use different halves of foldedness. -/
private lemma Folded.action (h : Folded E) {Y : Type} [Group Y] (u : Edge F → Y) :
    ∃ ρ : F →* Equiv.Perm (ℕ × Y), ∀ e ∈ E, ∀ z,
      ρ (of e.letter) (e.src, z) = (e.dst, u e * z) := by
  classical
  have step (l : Generators F) : ∃ σ : Equiv.Perm (ℕ × Y), ∀ e ∈ E, e.letter = l →
      ∀ z, σ (e.src, z) = (e.dst, u e * z) := by
    let D := E.filter fun e ↦ e.letter = l
    let s : D → ℕ := fun e ↦ e.val.src
    let t : D → ℕ := fun e ↦ e.val.dst
    have hi (a b : D) (hab : s a = s b ∨ t a = t b) : a = b := by
      have ha := Finset.mem_filter.mp a.property
      have hb := Finset.mem_filter.mp b.property
      exact Subtype.ext (h a ha.1 b hb.1 (ha.2.trans hb.2.symm) hab)
    have hs : Function.Injective s := fun a b eq ↦ hi a b (.inl eq)
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair s t hs (fun a b eq ↦ hi a b (.inr eq))
    let v := Function.extend s (fun e ↦ u e.val) (fun _ ↦ 1)
    refine ⟨(Equiv.prodCongrRight fun i ↦ Equiv.mulLeft (v i)).trans
      (σ.prodCongr (Equiv.refl Y)), ?_⟩
    intro e he hel z
    let a : D := ⟨e, Finset.mem_filter.mpr ⟨he, hel⟩⟩
    change (σ (s a), v (s a) * z) = (t a, u a.val * z)
    rw [hσ, show v (s a) = u a.val from hs.extend_apply _ _ a]
  choose σ hσ using step
  exact ⟨lift σ, fun e he z ↦ by rw [lift_of]; exact hσ _ e he rfl z⟩

open Classical in
private lemma Folded.free (h : Folded E) (hs : X ⊆ E) {p : ℕ → F} (h0 : p 0 = 1)
    (hw : ∀ i ∈ verts E, Walk X 0 i (p i)) :
    FreeOver (loops X) (loops E) ((E \ X).image (defect p)) := by
  classical
  intro Y _ f u
  have hd {e} (he : e ∈ X) : defect p e ∈ loops X :=
    ((hw _ (ends (hs he)).2).inv.mul (.edge e he)).mul (hw _ (ends (hs he)).1)
  let v := fun e ↦ if he : e ∈ X then f ⟨defect p e, hd he⟩ else u (defect p e)
  obtain ⟨ρ, hρ⟩ := h.action v
  have trans {i j : ℕ} {x : F} (a : Walk E i j x) : ∃ y : Y, ∀ z, ρ x (i, z) = (j, y * z) := by
    induction a with
    | refl => exact ⟨1, by simp⟩
    | edge e he => exact ⟨_, hρ e he⟩
    | mul _ _ ih ig =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨w, hw⟩ := ig
      exact ⟨y * w, by simp [Equiv.Perm.mul_apply, hw, hy, mul_assoc]⟩
    | @inv i j x _ ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨y⁻¹, fun z ↦ (ρ x).injective ?_⟩
      simp [hy]
  let g := fun x : loops E ↦ (ρ x.val (0, 1)).2
  have hg (x : loops E) (z : Y) : ρ x.val (0, z) = (0, g x * z) := by
    obtain ⟨y, hy⟩ := trans (show Walk E 0 0 x.val from x.property)
    simp [g, hy]
  have hmul (x y : loops E) : g (x * y) = g x * g y := by
    change (ρ (x.val * y.val) (0, 1)).2 = _
    rw [map_mul, Equiv.Perm.mul_apply, hg, hg, mul_one]
  have inner {i j : ℕ} {x : F} (a : Walk X i j x) :
      ∃ b : loops X, b.val = (p j)⁻¹ * x * p i ∧ ∀ z, ρ x (i, z) = (j, f b * z) := by
    induction a with
    | refl => exact ⟨1, by simp, by simp⟩
    | edge e he => exact ⟨⟨_, hd he⟩, rfl, fun z ↦ by simp [hρ e (hs he), v, he]⟩
    | mul _ _ ih ig =>
      obtain ⟨b, hb, hy⟩ := ih
      obtain ⟨c, hc, hw⟩ := ig
      exact ⟨b * c, by simp [hb, hc, mul_assoc],
        by simp [Equiv.Perm.mul_apply, hw, hy, mul_assoc]⟩
    | @inv i j x _ ih =>
      obtain ⟨b, hb, hy⟩ := ih
      refine ⟨b⁻¹, by simp [hb, mul_assoc], fun z ↦ (ρ x).injective ?_⟩
      simp [hy]
  have hp (i) (hi : i ∈ verts E) (z : Y) : ρ (p i) (0, z) = (i, z) := by
    obtain ⟨b, hb, hy⟩ := inner (hw i hi)
    have : b = 1 := Subtype.ext (by simp [hb, h0])
    simp [hy, this]
  refine ⟨MonoidHom.mk' g hmul, ?_, ?_⟩
  · intro a ha hb
    obtain ⟨b, he, hy⟩ := inner (show Walk X 0 0 a from ha)
    have : b = ⟨a, ha⟩ := Subtype.ext (by simpa [h0] using he)
    change (ρ a (0, 1)).2 = _
    simp [hy, this]
  · intro x hx hb
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
    change (ρ (defect p e) (0, 1)).2 = _
    have eq := (ρ (p e.dst)).symm_apply_apply (0, u (defect p e))
    rw [hp _ (ends he).2] at eq
    simp only [defect, map_mul, map_inv, Equiv.Perm.mul_apply, hp _ (ends he).1, hρ e he,
      mul_one, v, dite_eq_right hn]
    exact congrArg Prod.snd eq

/- For `X ⊆ E`, the number of additional edges minus the number of additional vertices
bounds the number of generators over `loops X`. Keep this bound as an inequality of sums
so that subtraction in the natural numbers cannot hide a negative difference. -/
private lemma generators (hx : Connected X) (he : Connected E) (hs : X ⊆ E) :
    ∃ S : Finset F, loops E = loops X ⊔ closure (S : Set F) ∧
      S.card + X.card + (verts E).card ≤ E.card + (verts X).card ∧
      (Folded E → FreeOver (loops X) (loops E) S) := by
  classical
  obtain ⟨D, hd, hc, hl, hv, hn⟩ := span hx he hs
  obtain ⟨p, hp, hw⟩ := hc.paths
  have hpath : ∀ i ∈ verts E, Walk D 0 i (p i) := fun i hi ↦ hw i (hv hi)
  refine ⟨(E \ D).image (defect p), ?_, ?_, ?_⟩
  · rw [← hl]
    refine le_antisymm (bound p hp _ ?_) (sup_le (loops_mono hd) ((closure_le _).mpr ?_))
    · intro e he
      by_cases h : e ∈ D
      · exact mem_sup_left (defect_mem hw h)
      exact mem_sup_right (subset_closure (Finset.mem_image_of_mem _
        (Finset.mem_sdiff.mpr ⟨he, h⟩)))
    · intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact defect_mem (fun i hi ↦ (hpath i hi).mono hd) (Finset.mem_sdiff.mp he).1
  · exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le _) _) hn
  · rw [← hl]
    exact fun h ↦ h.free hd hp hpath

/- A collision loses at least one edge. If the two edges aren't both in `X`, it loses
at least one edge outside `X`, even if other edges also coalesce. -/
private lemma loss {e d : Edge F} (he : e ∈ E) (hd : d ∈ E)
    (hne : e ≠ d) (hx : e ∉ X) (f : Edge F → Edge F) (hf : f e = f d) :
    (E.image f \ X.image f).card < (E \ X).card := by
  have hsub : E.image f \ X.image f ⊆ ((E \ X).erase e).image f := by
    intro a ha
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
    by_cases h : b = e
    · subst b
      have hd' : d ∉ X := fun h ↦ hn (Finset.mem_image.mpr ⟨d, h, hf.symm⟩)
      exact Finset.mem_image.mpr ⟨d, Finset.mem_erase.mpr ⟨hne.symm,
        Finset.mem_sdiff.mpr ⟨hd, hd'⟩⟩, hf.symm⟩
    have hb' : b ∉ X := fun h ↦ hn (Finset.mem_image_of_mem _ h)
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h, Finset.mem_sdiff.mpr ⟨hb, hb'⟩⟩)
  exact lt_of_le_of_lt ((Finset.card_le_card hsub).trans Finset.card_image_le)
    (Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨he, hx⟩))

private lemma collision {X : Diagram F} (h : ¬Folded E) :
    ∃ v w, v ∈ verts E ∧ w ∈ verts E ∧ v ≠ w ∧ v ≠ 0 ∧ (v ∈ verts X → w ∈ verts X) ∧
      Walk E v w 1 ∧ (Walk X v w 1 ∨
        (E.image (relabel (pinch v w)) \ X.image (relabel (pinch v w))).card < (E \ X).card) := by
  unfold Folded at h
  push Not at h
  obtain ⟨e, he, d, hd, hl, hside, hne⟩ := h
  have hp : ∃ v w, v ∈ verts E ∧ w ∈ verts E ∧ v ≠ w ∧
      (∀ r : ℕ → ℕ, r v = r w → relabel r e = relabel r d) ∧
      (∀ D : Diagram F, e ∈ D → d ∈ D → Walk D v w 1) := by
    rcases hside with ha | ha
    · refine ⟨e.dst, d.dst, (ends he).2, (ends hd).2, ?_, ?_, ?_⟩
      · intro h; exact hne (by cases e; cases d; simp_all only)
      · intro r hr; simp [relabel, ha, hl, hr]
      intro D h₁ h₂
      have h₃ := Walk.edge e h₁
      rw [ha, hl] at h₃
      simpa using (Walk.edge d h₂).mul h₃.inv
    · refine ⟨e.src, d.src, (ends he).1, (ends hd).1, ?_, ?_, ?_⟩
      · intro h; exact hne (by cases e; cases d; simp_all only)
      · intro r hr; simp [relabel, ha, hl, hr]
      intro D h₁ h₂
      have h₃ := Walk.edge e h₁
      rw [ha, hl] at h₃
      simpa using (Walk.edge d h₂).inv.mul h₃
  obtain ⟨i, j, hi, hj, hij, hf, hw⟩ := hp
  have ho : ∃ v w, v ∈ verts E ∧ w ∈ verts E ∧ v ≠ w ∧ v ≠ 0 ∧ (v ∈ verts X → w ∈ verts X) ∧
      relabel (pinch v w) e = relabel (pinch v w) d ∧
      (∀ D : Diagram F, e ∈ D → d ∈ D → Walk D v w 1) := by
    by_cases h : i ≠ 0 ∧ (i ∈ verts X → j ∈ verts X)
    · exact ⟨i, j, hi, hj, hij, h.1, h.2, hf _ (by simp [pinch]), hw⟩
    have hi' : i ∈ verts X := by
      by_contra hn
      exact h ⟨fun eq ↦ hn (eq.symm ▸ root X), fun hm ↦ (hn hm).elim⟩
    have hj' : j ≠ 0 := by
      rintro rfl
      exact h ⟨hij, fun _ ↦ root X⟩
    exact ⟨j, i, hj, hi, hij.symm, hj', fun _ ↦ hi', hf _ (by simp [pinch]),
      fun D a b ↦ by simpa using (hw D a b).inv⟩
  obtain ⟨v, w, hv, hw, hne', hz, hx, hr, hg⟩ := ho
  refine ⟨v, w, hv, hw, hne', hz, hx, hg E he hd, ?_⟩
  by_cases h₁ : e ∈ X
  · by_cases h₂ : d ∈ X
    · exact .inl (hg X h₁ h₂)
    exact .inr (loss hd he hne.symm h₂ _ hr.symm)
  exact .inr (loss he hd hne h₁ _ hr)

private lemma same_loops {v w : ℕ} (hc : Connected E) (hv : v ∈ verts E) (hw : w ∈ verts E)
    (hz : v ≠ 0) (h : Walk E v w 1) : loops (E.image (relabel (pinch v w))) = loops E := by
  obtain ⟨x, hx⟩ := hc v hv
  have hy : Walk E 0 w x := by simpa using h.mul hx
  rw [identify hc hv hw hz hx hy, sup_eq_left.mpr (zpowers_le.mpr (by simp))]

/- Fold until the graph is folded or the fold identifies two vertices of `X`. In the
latter case the image of `X` is smaller. If its subgroup grows, it gains one generator
and the bound on the number of remaining generators decreases strictly. -/
private lemma reduce {B : Subgroup F} {n : ℕ} {E : Diagram F} (hx : Connected X)
    (he : Connected E) (hs : X ⊆ E) (hl : loops E = B)
    (hk : E.card + (verts X).card ≤ X.card + (verts E).card + n) :
    (∃ S : Finset F, B = loops X ⊔ closure (S : Set F) ∧ S.card ≤ n ∧ FreeOver (loops X) B S) ∨
    ∃ D : Diagram F, Connected D ∧ (verts D).card < (verts X).card ∧
      (loops D = loops X ∨ ∃ c ∈ B, loops D = loops X ⊔ zpowers c ∧
        ∃ S : Finset F, B = loops D ⊔ closure (S : Set F) ∧ S.card < n) := by
  by_cases h : Folded E
  · obtain ⟨S, hg, hn, hf⟩ := generators hx he hs
    exact .inl ⟨S, hl.symm.trans hg, by omega, hl ▸ hf h⟩
  obtain ⟨v, w, hv, hw, hn, hz, hm, hwalk, hor⟩ := collision (X := X) h
  let r := pinch v w
  let D := X.image (relabel r)
  let Z := E.image (relabel r)
  have hr : r 0 = 0 := by simp [r, pinch, hz.symm]
  have hdz : D ⊆ Z := Finset.image_mono _ hs
  have ht : (verts Z).card + 1 = (verts E).card := shrink hv hw hn hz
  have hb : loops Z = B := (same_loops he hv hw hz hwalk).trans hl
  have hcost : Walk X v w 1 ∨ Z.card + X.card < E.card + D.card := by
    refine hor.imp_right fun h ↦ ?_
    change (Z \ D).card < (E \ X).card at h
    have := Finset.card_sdiff_add_card_eq_card hdz
    have := Finset.card_sdiff_add_card_eq_card hs
    omega
  by_cases a : v ∈ verts X
  · have b := hm a
    have ht' : (verts D).card + 1 = (verts X).card := shrink a b hn hz
    refine .inr ⟨D, hx.image hr, by omega, ?_⟩
    rcases hcost with hp | hc
    · exact .inl (same_loops hx a b hz hp)
    obtain ⟨x, hp⟩ := hx v a
    obtain ⟨y, hq⟩ := hx w b
    have hd : loops D = loops X ⊔ zpowers (y⁻¹ * x) := identify hx a b hz hp hq
    have hc' : y⁻¹ * x ∈ B := by
      rw [← hb]
      apply loops_mono hdz
      rw [hd]; exact mem_sup_right (mem_zpowers _)
    obtain ⟨S, hg, hj, -⟩ := generators (hx.image hr) (he.image hr) hdz
    change S.card + D.card + (verts Z).card ≤ Z.card + (verts D).card at hj
    exact .inr ⟨_, hc', hd, S, hb.symm.trans hg, by omega⟩
  · have hd : D = X := fixed a
    rw [hd] at hdz hcost
    have hc : Z.card < E.card := by
      rcases hcost with hp | hc
      · have ha {i j : ℕ} {x : F} (h : Walk X i j x) :
            i = j ∨ i ∈ verts X ∧ j ∈ verts X := by
          induction h with
          | refl => exact .inl rfl
          | edge e h => exact .inr (ends h)
          | mul _ _ ih ig => grind
          | inv _ ih => grind
        exact (a ((ha hp).resolve_left hn).1).elim
      omega
    exact reduce hx (show Connected Z from he.image hr) hdz hb (by omega)
termination_by E.card

variable {A B C : Subgroup F} {S T : Finset F} {Y : Type} [Group Y]

omit [IsFreeGroup F] in
private lemma generated (hg : B = A ⊔ closure (S : Set F)) (K : Subgroup B)
    (ha : ∀ a ∈ A, ∀ h : a ∈ B, (⟨a, h⟩ : B) ∈ K)
    (hs : ∀ s ∈ S, ∀ h : s ∈ B, (⟨s, h⟩ : B) ∈ K) : K = ⊤ := by
  have h : B ≤ K.map B.subtype := by
    refine hg.le.trans (sup_le ?_ ((closure_le _).mpr ?_))
    · intro a h
      have hb : a ∈ B := hg.ge (mem_sup_left h)
      exact ⟨⟨a, hb⟩, ha a h hb, rfl⟩
    · intro s h
      have hb : s ∈ B := hg.ge (mem_sup_right (subset_closure h))
      exact ⟨⟨s, hb⟩, hs s h hb, rfl⟩
  refine top_unique fun b _ ↦ ?_
  obtain ⟨x, hx, he⟩ := h b.property
  exact (show x = b from Subtype.ext he) ▸ hx

/- Substitute another generating set of the same size. Hopficity makes the substitution
invertible, so the extension property does not depend on the choice of generators. -/
private lemma FreeOver.change (h : FreeOver A B S) (ha : A.FG)
    (hg : B = A ⊔ closure (S : Set F)) (ht : B = A ⊔ closure (T : Set F))
    (hc : S.card = T.card) : FreeOver A B T := by
  classical
  have hab : A ≤ B := le_sup_left.trans hg.ge
  have hsb (s : S) : s.val ∈ B := hg.ge (mem_sup_right (subset_closure s.property))
  have htb (t : T) : t.val ∈ B := ht.ge (mem_sup_right (subset_closure t.property))
  let e := Finset.equivOfCardEq hc
  let u : F → B := fun s ↦ if hs : s ∈ S then ⟨(e ⟨s, hs⟩).val, htb _⟩ else 1
  obtain ⟨g, hga, hgs⟩ := h (inclusion hab) u
  have he (s : S) : g ⟨s, hsb s⟩ = ⟨e s, htb _⟩ := by
    rw [hgs _ s.property]; simp [u, s.property]
  have hsurj : Function.Surjective g := by
    rw [← MonoidHom.range_eq_top]
    apply generated ht
    · exact fun a h ha ↦ ⟨⟨a, ha⟩, hga _ h ha⟩
    intro t h ht
    obtain ⟨s, hs⟩ := e.surjective ⟨t, h⟩
    exact ⟨⟨s, hsb s⟩, (he s).trans (Subtype.ext (congrArg (fun t : T ↦ t.val) hs))⟩
  have : Group.FG B := (Group.fg_iff_subgroup_fg B).mpr (hg ▸ ha.sup (by infer_instance))
  obtain ⟨-, σ, hσ⟩ := injective_of_surjective_of_fg_and_shift_not_injective.1 B g hsurj
  intro Y _ f w
  obtain ⟨k, hka, hks⟩ := h f (fun x ↦ w (u x).val)
  refine ⟨k.comp σ.symm.toMonoidHom, ?_, ?_⟩
  · intro a ha hb
    have eq : σ.symm ⟨a, hb⟩ = (⟨a, hb⟩ : B) := σ.symm_apply_eq.mpr (by
      change _ = σ.toMonoidHom _
      rw [hσ, hga _ ha]; rfl)
    exact (congrArg k eq).trans (hka a ha hb)
  · intro t ht hb
    obtain ⟨s, hs⟩ := e.surjective ⟨t, ht⟩
    have eq : σ.symm ⟨t, hb⟩ = (⟨s, hsb s⟩ : B) := σ.symm_apply_eq.mpr (by
      change _ = σ.toMonoidHom _
      rw [hσ, he]; exact Subtype.ext (congrArg (fun t : T ↦ t.val) hs.symm))
    change k (σ.symm _) = _
    rw [eq, hks _ s.property, ← hgs _ s.property (hsb s), he]
    exact congrArg w (congrArg (fun t : T ↦ t.val) hs)

/- Restrict a permutation representation to a fiber on which the generators act as
translations. The translating elements define a homomorphism. -/
omit [IsFreeGroup F] in
private lemma translations {U V : Type} [Group U] (j : U → V) (hj : Function.Injective j)
    (ρ : B →* Equiv.Perm V) (hg : B = A ⊔ closure (S : Set F))
    (ha : ∀ a ∈ A, ∀ h : a ∈ B, ∃ u, ∀ v, ρ ⟨a, h⟩ (j v) = j (u * v))
    (hs : ∀ s ∈ S, ∀ h : s ∈ B, ∃ u, ∀ v, ρ ⟨s, h⟩ (j v) = j (u * v)) :
    ∃ g : B →* U, ∀ b, ρ b (j 1) = j (g b) := by
  let K : Subgroup B := {
    carrier := {b | ∃ u, ∀ v, ρ b (j v) = j (u * v)}
    one_mem' := ⟨1, by simp⟩
    mul_mem' := by
      rintro a b ⟨u, hu⟩ ⟨v, hv⟩
      exact ⟨u * v, by simp [Equiv.Perm.mul_apply, hv, hu, mul_assoc]⟩
    inv_mem' := by
      rintro a ⟨u, hu⟩
      exact ⟨u⁻¹, fun v ↦ (ρ a).injective (by simp [hu])⟩ }
  have ht := generated hg K ha hs
  have hx (b : B) : ∃ u, ∀ v, ρ b (j v) = j (u * v) := show b ∈ K from ht.ge trivial
  choose g h using hx
  have h1 (b) : ρ b (j 1) = j (g b) := by simpa using h b 1
  refine ⟨MonoidHom.mk' g (fun a b ↦ hj ?_), h1⟩
  rw [← h1, map_mul, Equiv.Perm.mul_apply, h1, h]

/- If `φ(c)` is free over `B`, then `c` is free over `A` whenever `φ(A) ≤ B`.
Induce the given action of `A` to `F` by conjugating left translation on `F × Y`.
Only its restriction to `A × Y` matters, so an arbitrary extension of `f` as a function
is enough. In particular `φ(A)` need not be a retract of `B`. -/
omit [IsFreeGroup F] in
private lemma descend (φ : F ≃* F) (c : F) (ha : A.map φ.toMonoidHom ≤ B)
    (h : FreeOver B C {φ c}) (hb : B ≤ C) (hc : φ c ∈ C) :
    FreeOver A (A ⊔ zpowers c) {c} := by
  classical
  intro Y _ f u
  let p : F → Y := fun x ↦ if hx : x ∈ A then f ⟨x, hx⟩ else 1
  let e := Equiv.prodCongrRight fun x ↦ Equiv.mulLeft (p x)
  let r : F →* Equiv.Perm (F × Y) := MonoidHom.mk'
    (fun x ↦ (Equiv.mulLeft x).prodCongr (Equiv.refl Y)) (by
      intro a b; ext z <;> simp [Equiv.Perm.mul_apply, mul_assoc])
  let σ := (MulAut.conj e).toMonoidHom.comp ((r.comp φ.symm.toMonoidHom).comp B.subtype)
  let τ := (Equiv.refl F).prodCongr (Equiv.mulLeft (u c))
  obtain ⟨g, hg, hτ⟩ := h σ (fun _ ↦ τ)
  let D := A ⊔ zpowers c
  have hd : D ≤ C.comap φ.toMonoidHom :=
    sup_le (map_le_iff_le_comap.mp (ha.trans hb)) (zpowers_le.mpr hc)
  let ψ := (φ.toMonoidHom.comp D.subtype).codRestrict C (fun x ↦ hd x.property)
  let ρ := g.comp ψ
  let j : A × Y → F × Y := fun z ↦ (z.1.val, z.2)
  have hj : Function.Injective j := fun a b eq ↦ Prod.ext
    (Subtype.ext (congrArg Prod.fst eq)) (congrArg (fun z : F × Y ↦ z.2) eq)
  have act (a : F) (h : a ∈ A) (h' : a ∈ D) (z : A × Y) :
      ρ ⟨a, h'⟩ (j z) = j ((⟨a, h⟩, f ⟨a, h⟩) * z) := by
    have hm : φ a ∈ B := ha ⟨a, h, rfl⟩
    change g ⟨φ a, hb hm⟩ (j z) = _
    rw [hg (φ a) hm (hb hm)]
    change (e * r (φ.symm (φ a)) * e⁻¹) (j z) = _
    rw [φ.symm_apply_apply]
    have hp : p (a * z.1.val) = f ⟨a, h⟩ * f z.1 := by
      rw [← map_mul]; simp only [p, dite_eq_left (A.mul_mem h z.1.property)]; rfl
    change (a * z.1.val, p (a * z.1.val) * ((p z.1.val)⁻¹ * z.2)) = _
    rw [hp]; simp [p, j, z.1.property, mul_assoc]
  have act' (h : c ∈ D) (z : A × Y) : ρ ⟨c, h⟩ (j z) = j (((1 : A), u c) * z) := by
    change g ⟨φ c, hc⟩ (j z) = _
    rw [hτ (φ c) (Finset.mem_singleton_self _) hc]
    simp [τ, j]
  have hgen : D = A ⊔ closure (↑({c} : Finset F) : Set F) := by simp [D, zpowers_eq_closure]
  obtain ⟨l, hl⟩ := translations j hj ρ hgen (fun a h h' ↦ ⟨_, act a h h'⟩) (by
    intro x hx hx'
    obtain rfl := Finset.mem_singleton.mp hx
    exact ⟨_, act' hx'⟩)
  refine ⟨(MonoidHom.snd A Y).comp l, ?_, ?_⟩
  · intro a ha hd
    have he := (hl ⟨a, hd⟩).symm.trans (act a ha hd 1)
    rw [mul_one] at he
    exact congrArg Prod.snd (hj he)
  · intro x hx hd
    obtain rfl := Finset.mem_singleton.mp hx
    have he := (hl ⟨x, hd⟩).symm.trans (act' hd 1)
    rw [mul_one] at he
    exact congrArg Prod.snd (hj he)

/- Separate the last generator from the others, over the subgroup they generate. -/
omit [IsFreeGroup F] in
private lemma FreeOver.last [DecidableEq F] {z : F} (h : FreeOver A C (insert z T))
    (hb : B = A ⊔ closure (T : Set F)) (hbc : B ≤ C) (hz : z ∉ T) : FreeOver B C {z} := by
  classical
  intro Y _ f u
  have hab : A ≤ B := le_sup_left.trans hb.ge
  let w := fun a ↦ if ha : a ∈ T then f ⟨a, hb.ge (mem_sup_right (subset_closure ha))⟩ else u a
  obtain ⟨g, hg, hw⟩ := h (f.comp (inclusion hab)) w
  have he : (g.comp (inclusion hbc)).eqLocus f = ⊤ := by
    apply generated hb
    · exact fun a ha hm ↦ hg a ha (hbc hm)
    intro t ht hm
    change g ⟨t, hbc hm⟩ = f ⟨t, hm⟩
    rw [hw _ (Finset.mem_insert_of_mem ht)]; simp [w, ht]
  refine ⟨g, fun a ha _ ↦ show (⟨a, ha⟩ : B) ∈ (g.comp (inclusion hbc)).eqLocus f from
    he.ge trivial, ?_⟩
  intro s hs hm
  obtain rfl := Finset.mem_singleton.mp hs
  rw [hw _ (Finset.mem_insert_self ..)]; simp [w, hz]

variable (φ : F ≃* F)

private def next (A : Subgroup F) : Subgroup F := A ⊔ A.map φ.toMonoidHom

omit [IsFreeGroup F] in
private lemma exceptional [DecidableEq F] (c : F) (hc : c ∈ next φ A)
    (hg : next φ A = (A ⊔ zpowers c) ⊔ closure (T : Set F)) (hn : φ c ∉ T)
    (h : FreeOver (A ⊔ zpowers c) (next φ (A ⊔ zpowers c)) (insert (φ c) T)) :
    FreeOver A (next φ A) (insert c T) := by
  have hb : next φ A ≤ next φ (A ⊔ zpowers c) := sup_le_sup le_sup_left (map_mono le_sup_left)
  have hf := descend (A := A) φ c le_sup_right (h.last hg hb hn) hb
    (mem_sup_right ⟨c, mem_sup_right (mem_zpowers _), rfl⟩)
  intro Y _ f u
  obtain ⟨g, ha, hgc⟩ := hf f u
  obtain ⟨l, hl, ht⟩ := h g u
  refine ⟨l.comp (inclusion hb), ?_, ?_⟩
  · intro a hm hm'
    exact (hl a (mem_sup_left hm) (hb hm')).trans (ha a hm _)
  intro s hs hm
  rcases Finset.mem_insert.mp hs with rfl | hs
  · exact (hl s (mem_sup_right (mem_zpowers _)) (hb hc)).trans
      (hgc _ (Finset.mem_singleton_self _) _)
  exact ht _ (Finset.mem_insert_of_mem hs) (hb hm)

private def Minimal (L : Subgroup F) (n : ℕ) : Prop :=
  ∀ A : Subgroup F, L ≤ A → A.FG → ∀ S : Finset F,
    next φ A = A ⊔ closure (S : Set F) → n ≤ S.card

/- Induct on the number of vertices representing `A`. An exceptional fold replaces an
old generator `c` by `φ c` when we move from `A` to `A ⊔ ⟨c⟩`. Minimality forces this
new generator to be independent of the remaining ones. -/
private lemma minimal_free {L : Subgroup F} {n : ℕ} (hm : Minimal φ L n)
    {A : Subgroup F} {T : Finset F} {X : Diagram F} (ha : L ≤ A) (hfg : A.FG)
    (ht : next φ A = A ⊔ closure (T : Set F)) (hn : T.card ≤ n)
    (hx : Connected X) (hl : loops X = A) : FreeOver A (next φ A) T := by
  classical
  obtain ⟨E, hs, he, hg, hk⟩ := attach hx T
  rw [hl, ← ht] at hg
  have h := reduce hx he hs hg (n := n) (by omega)
  rw [hl] at h
  have aux {R : Finset F} (hr : next φ A = A ⊔ closure (R : Set F)) (hcard : R.card ≤ n)
      (hf : FreeOver A (next φ A) R) : FreeOver A (next φ A) T := by
    have := hm A ha hfg R hr
    have := hm A ha hfg T ht
    exact hf.change hfg hr ht (by omega)
  rcases h with ⟨R, hr, hc, hf⟩ | ⟨D, hd, hlt, heq | ⟨c, hc, heq, R, hr, hcard⟩⟩
  · exact aux hr hc hf
  · exact minimal_free hm ha hfg ht hn hd heq
  rw [heq] at hr
  have hgen : next φ A = A ⊔ closure (↑(insert c R) : Set F) := by
    rw [Finset.coe_insert, ← Set.singleton_union, closure_union, ← zpowers_eq_closure,
      ← sup_assoc, ← hr]
  have hn' : (insert (φ c) R).card ≤ n := (Finset.card_insert_le ..).trans hcard
  have hg' : next φ (A ⊔ zpowers c) = (A ⊔ zpowers c) ⊔ closure (↑(insert (φ c) R) : Set F) := by
    rw [Finset.coe_insert, ← Set.union_singleton, closure_union, ← zpowers_eq_closure,
      ← sup_assoc, ← hr]
    unfold next
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, ← sup_assoc, sup_right_comm A]
    change (next φ A ⊔ zpowers c) ⊔ zpowers (φ c) = _
    rw [sup_eq_left.mpr (zpowers_le.mpr hc)]
    rfl
  have hfg' := hfg.sup (show (zpowers c).FG by infer_instance)
  have hle := ha.trans (le_sup_left (b := zpowers c))
  have hnot : φ c ∉ R := by
    intro hin
    have := hm _ hle hfg' _ hg'
    rw [Finset.insert_eq_of_mem hin] at this
    omega
  have hf := minimal_free hm hle hfg' hg' hn' hd heq
  exact aux hgen ((Finset.card_insert_le ..).trans hcard) (exceptional φ c hc hr hnot hf)
termination_by (verts X).card

/- At successive heights the new generators are just the images of the old ones.
A compatible map extends by prescribing their values, then agrees on all the previous
elements by the generation property. -/
private def Compatible (ψ : Y ≃* Y) (f : next φ A →* Y) : Prop :=
  ∀ a (ha : a ∈ A), f ⟨φ a, mem_sup_right ⟨a, ha, rfl⟩⟩ = ψ (f ⟨a, mem_sup_left ha⟩)

private lemma step {L : Subgroup F} {n : ℕ} (hm : Minimal φ L n) (ha : L ≤ A) (hfg : A.FG)
    (ht : next φ A = A ⊔ closure (T : Set F)) (hn : T.card ≤ n)
    (ψ : Y ≃* Y) (f : next φ A →* Y) (hc : Compatible φ ψ f) :
    ∃ (S : Finset F) (g : next φ (next φ A) →* Y),
      next φ (next φ A) = next φ A ⊔ closure (S : Set F) ∧ S.card ≤ n ∧ Compatible φ ψ g ∧
      (∀ b : next φ A, g ⟨b.val, mem_sup_left b.property⟩ = f b) := by
  classical
  let B := next φ A
  let C := next φ B
  let S := T.image φ.toMonoidHom
  have hg : next φ B = B ⊔ closure (S : Set F) := by
    have he : B.map φ.toMonoidHom = A.map φ.toMonoidHom ⊔ closure (S : Set F) := by
      rw [show B = A ⊔ closure (T : Set F) from ht, Subgroup.map_sup,
        MonoidHom.map_closure, show (S : Set F) = _ from Finset.coe_image]
    change B ⊔ B.map _ = _
    rw [he, ← sup_assoc, sup_eq_left.mpr (show A.map φ.toMonoidHom ≤ B from le_sup_right)]
  have hs : S.card ≤ n := Finset.card_image_le.trans hn
  have hb : (next φ A).FG := ht ▸ hfg.sup (by infer_instance)
  obtain ⟨X, hx, hl⟩ := diagram hb
  have hf := minimal_free φ hm (ha.trans (show A ≤ B from le_sup_left)) hb hg hs hx hl
  let w : F → Y := fun x ↦ if h : φ.symm x ∈ B then ψ (f ⟨φ.symm x, h⟩) else 1
  obtain ⟨g, hgf, hgw⟩ := hf f w
  have h₁ (b : B) : g ⟨b.val, mem_sup_left b.property⟩ = f b := hgf _ _ _
  refine ⟨S, g, hg, hs, ?_, h₁⟩
  let l : B →* C := (φ.toMonoidHom.comp B.subtype).codRestrict C
    (fun x ↦ mem_sup_right ⟨x.val, x.property, rfl⟩)
  have he : (g.comp l).eqLocus (ψ.toMonoidHom.comp f) = ⊤ := by
    apply generated ht
    · intro a ha hb
      have hφ : φ a ∈ B := mem_sup_right ⟨a, ha, rfl⟩
      exact (hgf _ hφ _).trans (hc _ ha)
    intro t h ht
    have hφ : φ t ∈ S := Finset.mem_image_of_mem φ.toMonoidHom h
    have hm : φ t ∈ next φ B := mem_sup_right ⟨t, ht, rfl⟩
    exact (hgw _ hφ hm).trans (by simp [w, B, ht])
  intro b hb
  exact (show (⟨b, hb⟩ : B) ∈ (g.comp l).eqLocus (ψ.toMonoidHom.comp f) from he.ge trivial).trans
    (congrArg ψ (h₁ ⟨b, hb⟩).symm)

private def window {P : Type} [Group P] (σ : P ≃* P) (R : Subgroup P) : ℕ → Subgroup P
  | 0 => R
  | n + 1 => window σ R n ⊔ (window σ R n).map σ.toMonoidHom

private def graph (f : A →* Y) : Subgroup (F × Y) := (A.subtype.prod f).range

private lemma positive {L : Subgroup F} {n : ℕ} (hm : Minimal φ L n) (ha : L ≤ A) (hfg : A.FG)
    (ht : next φ A = A ⊔ closure (T : Set F)) (hn : T.card ≤ n)
    (ψ : Y ≃* Y) (f : next φ A →* Y) (hc : Compatible φ ψ f) (i : ℕ) :
    ∃ (D : Subgroup F) (R : Finset F) (g : next φ D →* Y), L ≤ D ∧ D.FG ∧
      next φ D = D ⊔ closure (R : Set F) ∧ R.card ≤ n ∧ Compatible φ ψ g ∧
      window (φ.prodCongr ψ) (graph f) i ≤ graph g := by
  induction i with
  | zero => exact ⟨A, T, f, ha, hfg, ht, hn, hc, le_rfl⟩
  | succ i ih =>
    obtain ⟨D, R, g, hd, hfg, hr, hk, hcomp, hw⟩ := ih
    obtain ⟨S, l, hs, hn, hcl, hl⟩ := step φ hm hd hfg hr hk ψ g hcomp
    have hfd : (next φ D).FG := hr ▸ hfg.sup (by infer_instance)
    refine ⟨next φ D, S, l, hd.trans le_sup_left, hfd, hs, hn, hcl, ?_⟩
    rw [window]
    refine sup_le (hw.trans ?_) ((map_mono hw).trans ?_)
    · rintro _ ⟨b, rfl⟩
      exact ⟨⟨b.val, mem_sup_left b.property⟩, Prod.ext rfl (hl b)⟩
    · rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨⟨φ b.val, mem_sup_right ⟨_, b.property, rfl⟩⟩,
        Prod.ext rfl ((hcl _ b.property).trans (congrArg ψ (hl b)))⟩

/- Take the union of the positive windows, then allow an arbitrary common shift.
Each element involves only finitely many heights. -/
omit [IsFreeGroup F] in
private lemma two_sided (ψ : Y ≃* Y) (R : Subgroup (F × Y))
    (hf : ∀ n y, (1, y) ∈ window (φ.prodCongr ψ) R n → y = 1) :
    ∃ H : Subgroup (F × Y), R ≤ H ∧ (∀ x y, (x, y) ∈ H ↔ (φ x, ψ y) ∈ H) ∧
      ∀ y, (1, y) ∈ H → y = 1 := by
  let σ : MulAut (F × Y) := φ.prodCongr ψ
  let U := ⨆ i, window σ R i
  have hm : Monotone (window σ R) := monotone_nat_of_le_succ fun n ↦ by
    rw [window]; exact le_sup_left
  have hup {p : F × Y} (h : p ∈ U) : σ p ∈ U := by
    obtain ⟨n, hn⟩ := (mem_iSup_of_directed hm.directed_le).mp h
    apply mem_iSup_of_mem (S := window σ R) (n + 1)
    rw [window]
    exact mem_sup_right ⟨p, hn, rfl⟩
  let K := fun n : ℕ ↦ U.comap (σ ^ n).toMonoidHom
  have hk : Monotone K := monotone_nat_of_le_succ fun n p h ↦ by
    change (σ ^ (n + 1)) p ∈ U
    rw [pow_succ', MulAut.mul_apply]
    exact hup h
  have mem (p : F × Y) : p ∈ ⨆ i, K i ↔ ∃ i : ℕ, (σ ^ i) p ∈ U :=
    mem_iSup_of_directed hk.directed_le
  refine ⟨⨆ i, K i, fun p hp ↦ (mem p).mpr ⟨0, ?_⟩, ?_, ?_⟩
  · rw [pow_zero]
    exact mem_iSup_of_mem (S := window σ R) 0 hp
  · intro x y
    change (x, y) ∈ _ ↔ σ (x, y) ∈ _
    rw [mem, mem]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, by rw [← MulAut.mul_apply, ← pow_succ, pow_succ', MulAut.mul_apply]; exact hup hi⟩
    · rintro ⟨i, hi⟩; exact ⟨i + 1, by rw [pow_succ, MulAut.mul_apply]; exact hi⟩
  · intro y hy
    obtain ⟨i, hi⟩ := (mem _).mp hy
    obtain ⟨n, hn⟩ := (mem_iSup_of_directed hm.directed_le).mp hi
    have hfst (i : ℕ) : ((σ ^ i) (1, y)).1 = 1 := by
      induction i with
      | zero => rw [pow_zero]; rfl
      | succ i ih =>
        rw [pow_succ', MulAut.mul_apply]
        change φ ((σ ^ i) (1, y)).1 = 1
        rw [ih, map_one]
    have he : (σ ^ i) (1, y) = 1 := by
      refine Prod.ext (hfst i) (hf n _ ?_)
      exact (show (1, ((σ ^ i) (1, y)).2) = (σ ^ i) (1, y) from
        Prod.ext (hfst i).symm rfl).symm ▸ hn
    have h := (σ ^ i).injective (he.trans (map_one _).symm)
    exact congrArg Prod.snd h

/-- Given a finitely generated seed `L` in a free group, enlarge it to a finitely generated
`A` so that compatibility on `A` suffices to extend a homomorphism on `A ⊔ φ(A)` to all
translates. The extension is expressed by its graph: a subgroup invariant under simultaneous
translation with trivial kernel for the first projection. -/
private lemma exists_invariant_graph (L : Subgroup F) (hL : L.FG) :
    ∃ A : Subgroup F, L ≤ A ∧ A.FG ∧
      ∀ (Y : Type) [Group Y] (ψ : Y ≃* Y) (f : (A ⊔ A.map φ.toMonoidHom : Subgroup F) →* Y),
        (∀ a (ha : a ∈ A), f ⟨φ a, mem_sup_right ⟨a, ha, rfl⟩⟩ = ψ (f ⟨a, mem_sup_left ha⟩)) →
        ∃ H : Subgroup (F × Y), (∀ b, (b.val, f b) ∈ H) ∧
          (∀ x y, (x, y) ∈ H ↔ (φ x, ψ y) ∈ H) ∧ ∀ y, (1, y) ∈ H → y = 1 := by
  classical
  have hex : ∃ n, ∃ (A : Subgroup F) (T : Finset F), L ≤ A ∧ A.FG ∧
      next φ A = A ⊔ closure (T : Set F) ∧ T.card = n := by
    obtain ⟨S, hs⟩ := Subgroup.isMulFG_iff.mp hL
    refine ⟨_, L, S.image φ.toMonoidHom, le_rfl, hL, ?_, rfl⟩
    rw [Finset.coe_image, ← MonoidHom.map_closure, hs]; rfl
  have hm : Minimal φ L (Nat.find hex) := fun A ha hfg S hs ↦
    Nat.find_min' hex ⟨A, S, ha, hfg, hs, rfl⟩
  obtain ⟨A, T, ha, hfg, ht, hn⟩ := Nat.find_spec hex
  refine ⟨A, ha, hfg, ?_⟩
  intro Y _ ψ f hf
  have aux (i : ℕ) (y : Y) (hy : (1, y) ∈ window (φ.prodCongr ψ) (graph f) i) : y = 1 := by
    obtain ⟨D, -, g, -, -, -, -, -, h⟩ := positive φ hm ha hfg ht hn.le ψ f hf i
    obtain ⟨b, hb⟩ := h hy
    have he : b = 1 := Subtype.ext (congrArg Prod.fst hb)
    exact (show g b = y from congrArg Prod.snd hb).symm.trans (by rw [he, map_one])
  obtain ⟨H, h, he, h1⟩ := two_sided φ ψ (graph f) aux
  exact ⟨H, fun b ↦ h ⟨b, rfl⟩, he, h1⟩

end

end CyclicFreeKernel

/-! ## A presentation with one stable letter -/

namespace MathlibExt.GroupTheory.FreeByCyclicFinitelyPresentedKourovka4Problem8Wanted

open Subgroup Monoid.Coprod

/-- Kourovka 4.8 (G. Baumslag): a finitely generated free-by-cyclic group `G` (with a free normal
subgroup `N` and `G / N` cyclic) is finitely presented; moreover every finitely generated subgroup
of `G` is finitely presented. -/
@[expose] public def freeByCyclicFinitelyPresented : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] (N : Subgroup G) [N.Normal], IsFreeGroup N →
    IsCyclic (G ⧸ N) →
      Group.IsFinitelyPresented G ∧ ∀ H : Subgroup G, Group.FG H → Group.IsFinitelyPresented H

variable {G A B Y : Type} [Group G] [Group A] [Group B] [Group Y]

/- The two-valued assignments singling out distinct basis elements are distinguished
on any generating set. In particular the basis must be finite. -/
private lemma presented_free (B : Type) [Group B] [IsFreeGroup B] [Group.FG B] :
    Group.IsFinitelyPresented B := by
  classical
  obtain ⟨S, hs⟩ := Group.isMulFG_iff.mp (inferInstance : Group.FG B)
  let χ (i : IsFreeGroup.Generators B) : B →* Equiv.Perm Bool :=
    IsFreeGroup.lift fun j ↦ if i = j then Equiv.swap true false else 1
  have : Finite (IsFreeGroup.Generators B) := by
    refine Finite.of_injective (fun i (s : S) ↦ χ i s) ?_
    intro i j h
    have hχ : χ i = χ j := MonoidHom.eq_of_eqOn_dense hs (fun _ hx ↦ congrFun h ⟨_, hx⟩)
    by_contra hn
    have h' := DFunLike.congr_fun hχ (IsFreeGroup.of i)
    simpa [χ, Ne.symm hn] using congrArg (fun σ : Equiv.Perm Bool ↦ σ true) h'
  exact Group.IsFinitelyPresented.equiv (IsFreeGroup.mulEquiv B)

/- A finite presentation by two inclusions and one power relation. To check that the
listed relations suffice, it is enough to extend each compatible assignment to a subgroup
of `G × Y` whose projection to `G` is injective. -/
private lemma present [Group.FG A] [Group.IsFinitelyPresented B]
    (l r : A →* B) (v : B →* G) (t : G) (m : ℕ) (b : B)
    (hgen : ∀ K : Subgroup G, t ∈ K → (∀ x, v x ∈ K) → K = ⊤)
    (hconj : ∀ a, t * v (l a) * t⁻¹ = v (r a)) (hpow : t ^ m = v b)
    (hext : ∀ (Y : Type) [Group Y] (f : B →* Y) (u : Y),
      (∀ a, u * f (l a) * u⁻¹ = f (r a)) → u ^ m = f b →
      ∃ H : Subgroup (G × Y), (∀ x, (v x, f x) ∈ H) ∧ (t, u) ∈ H ∧
        ∀ y, (1, y) ∈ H → y = 1) : Group.IsFinitelyPresented G := by
  let W := Monoid.Coprod B (Multiplicative ℤ)
  let i : B →* W := inl
  let s : W := inr (Multiplicative.ofAdd (1 : ℤ))
  let π : W →* G := lift v (zpowersHom G t)
  have hi (x : B) : π (i x) = v x := rfl
  have ht : π s = t := by change t ^ (1 : ℤ) = t; exact zpow_one _
  have hp : Function.Surjective π := MonoidHom.range_eq_top.mp
    (hgen _ ⟨s, ht⟩ fun x ↦ ⟨i x, hi x⟩)
  obtain ⟨S, hs, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG A)
  let rel := fun a ↦ s * i (l a) * s⁻¹ * (i (r a))⁻¹
  let R := insert (s ^ m * (i b)⁻¹) (rel '' S)
  refine Group.IsFinitelyPresented.of_surjective π hp ⟨R, (hfin.image rel).insert _,
    le_antisymm (normalClosure_le_normal ?_) ?_⟩
  · rintro x (rfl | ⟨a, -, rfl⟩)
    · simp [MonoidHom.mem_ker, ht, hi, hpow]
    · simp [MonoidHom.mem_ker, rel, ht, hi, hconj]
  let q := QuotientGroup.mk' (normalClosure R)
  let f := q.comp i
  let u := q s
  have hr (x) (hx : x ∈ R) : q x = 1 := (QuotientGroup.eq_one_iff x).mpr (subset_normalClosure hx)
  have hu : u ^ m = f b := by
    have h := hr _ (Set.mem_insert _ _)
    rw [map_mul, map_pow, map_inv, mul_inv_eq_one] at h
    exact h
  have hrel : (MulAut.conj u).toMonoidHom.comp (f.comp l) = f.comp r := by
    apply MonoidHom.eq_of_eqOn_dense hs
    intro a ha
    have h := hr _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem rel ha))
    simp only [rel, map_mul, map_inv, mul_inv_eq_one] at h
    exact h
  obtain ⟨H, hx, ht', h1⟩ := hext _ f u (fun a ↦ DFunLike.congr_fun hrel a) hu
  have hw (w : W) : (π w, q w) ∈ H := by
    induction w using Monoid.Coprod.induction_on with
    | inl x => exact hx x
    | inr n =>
      have he : (inr n : W) = s ^ n.toAdd := by
        change _ = inr (Multiplicative.ofAdd (1 : ℤ)) ^ n.toAdd
        rw [← map_zpow, ← ofAdd_zsmul]; simp
      rw [he, map_zpow, map_zpow, ht]
      exact H.zpow_mem ht' _
    | mul x y ih ig => rw [map_mul, map_mul]; exact H.mul_mem ih ig
  intro w h
  apply (QuotientGroup.eq_one_iff w).mp
  exact h1 (q w) (by simpa only [show π w = 1 from h] using hw w)

variable (N : Subgroup G) [N.Normal]

/- Adjoin the stable letter to the invariant graph. If a product has trivial first
coordinate, its exponent is divisible by the order of the cyclic quotient generator,
so the power relation puts the entire product back in the graph. -/
private lemma adjoin (t : G) (u : Y) (H : Subgroup (N × Y))
    (hs : ∀ x y, (x, y) ∈ H ↔ (MulAut.conjNormal t x, MulAut.conj u y) ∈ H)
    (h1 : ∀ y, (1, y) ∈ H → y = 1) (b : N)
    (hb : b.val = t ^ orderOf (QuotientGroup.mk' N t))
    (hp : (b, u ^ orderOf (QuotientGroup.mk' N t)) ∈ H) :
    ∃ K : Subgroup (G × Y), (∀ x : N, ∀ y, (x, y) ∈ H → (x.val, y) ∈ K) ∧
      (t, u) ∈ K ∧ ∀ y, (1, y) ∈ K → y = 1 := by
  let j := (N.subtype.comp (MonoidHom.fst N Y)).prod (MonoidHom.snd N Y)
  let K := H.map j
  let s := (t, u)
  let φ : MulAut N := MulAut.conjNormal t
  let ψ := MulAut.conj u
  have hj (x : N) (y : Y) : j (φ x, ψ y) = s * j (x, y) * s⁻¹ := rfl
  have hn : zpowers s ≤ normalizer (K : Set (G × Y)) := by
    rw [zpowers_le, mem_normalizer_iff]
    intro z
    constructor
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      exact ⟨_, (hs x y).mp h, hj x y⟩
    · rintro ⟨⟨x, y⟩, h, he⟩
      obtain ⟨a, rfl⟩ := φ.surjective x
      obtain ⟨c, rfl⟩ := ψ.surjective y
      exact ⟨_, (hs a c).mpr h, (MulAut.conj s).injective ((hj a c).symm.trans he)⟩
  refine ⟨K ⊔ zpowers s, fun x y h ↦ mem_sup_left ⟨(x, y), h, rfl⟩,
    mem_sup_right (mem_zpowers s), ?_⟩
  intro y hy
  rw [← SetLike.mem_coe, coe_mul_of_right_le_normalizer_left K _ hn] at hy
  obtain ⟨p, h, _, ha, he⟩ := Set.mem_mul.mp hy
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp ha
  have ht : QuotientGroup.mk' N (t ^ n) = 1 := by
    obtain ⟨⟨x, z⟩, -, rfl⟩ := h
    have eq : x.val * t ^ n = 1 := congrArg Prod.fst he
    have hq : QuotientGroup.mk' N x.val = 1 := (QuotientGroup.eq_one_iff _).mpr x.property
    simpa only [map_mul, hq, one_mul, map_one] using congrArg (QuotientGroup.mk' N) eq
  rw [map_zpow, ← orderOf_dvd_iff_zpow_eq_one] at ht
  have hm : s ^ orderOf (QuotientGroup.mk' N t) ∈ K := by
    refine ⟨_, hp, Prod.ext ?_ rfl⟩
    exact hb
  have h' : s ^ n ∈ K := by
    obtain ⟨k, rfl⟩ := ht
    rw [zpow_mul, zpow_natCast]
    exact K.zpow_mem hm _
  have hmem : (1, y) ∈ K := he ▸ K.mul_mem h h'
  obtain ⟨⟨x, z⟩, hx, hxy⟩ := hmem
  have hx1 : x = 1 := Subtype.ext (congrArg Prod.fst hxy)
  have hz : z = y := congrArg Prod.snd hxy
  exact h1 y (by rwa [hx1, hz] at hx)

/- Replace each generator by a kernel element times a power of `t`. -/
private lemma seed [Group.FG G] (t : G)
    (ht : ∀ x, x ∈ zpowers (QuotientGroup.mk' N t)) (b : N) :
    ∃ L : Subgroup N, L.FG ∧ b ∈ L ∧
      ∀ K : Subgroup G, t ∈ K → (∀ x ∈ L, (x : G) ∈ K) → K = ⊤ := by
  classical
  let q := QuotientGroup.mk' N
  have h (x : G) : ∃ a : N, ∃ n : ℤ, a.val * t ^ n = x := by
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp (ht (q x))
    have hx : x * (t ^ n)⁻¹ ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q _ = 1
      rw [map_mul, map_inv, map_zpow, show q t ^ n = q x from hn, mul_inv_cancel]
    exact ⟨⟨_, hx⟩, n, inv_mul_cancel_right _ _⟩
  choose a n ha using h
  obtain ⟨S, hs, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  refine ⟨closure (insert b (a '' S)), ?_, subset_closure (Set.mem_insert _ _), ?_⟩
  · exact (Subgroup.fg_iff _).mpr ⟨_, rfl, (hfin.image a).insert b⟩
  intro K ht hk
  refine top_unique (hs.ge.trans ((closure_le _).mpr ?_))
  intro x hx
  rw [← ha x]
  exact K.mul_mem (hk (a x) (subset_closure (Set.mem_insert_of_mem _ (Set.mem_image_of_mem a hx))))
    (K.zpow_mem ht _)

private lemma finitelyPresented [Group.FG G] [IsFreeGroup N] [IsCyclic (G ⧸ N)] :
    Group.IsFinitelyPresented G := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := G ⧸ N)
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective N z
  let m := orderOf (QuotientGroup.mk' N t)
  have ht : t ^ m ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N _ = _
    rw [map_pow]; exact pow_orderOf_eq_one _
  let b : N := ⟨_, ht⟩
  obtain ⟨L, hL, hb, hgen⟩ := seed N t hz b
  let φ : MulAut N := MulAut.conjNormal t
  obtain ⟨A, ha, hfg, he⟩ := CyclicFreeKernel.exists_invariant_graph φ L hL
  let B := A ⊔ A.map φ.toMonoidHom
  let l : A →* B := inclusion le_sup_left
  let r : A →* B := (φ.toMonoidHom.comp A.subtype).codRestrict B
    (fun a ↦ mem_sup_right ⟨_, a.property, rfl⟩)
  let v := N.subtype.comp B.subtype
  have hB : B.FG := by
    apply hfg.sup
    obtain ⟨S, hs, hfin⟩ := A.fg_iff.mp hfg
    exact (Subgroup.fg_iff _).mpr ⟨_, by rw [← MonoidHom.map_closure, hs],
      hfin.image φ.toMonoidHom⟩
  have : Group.FG A := (Group.fg_iff_subgroup_fg A).mpr hfg
  have : Group.FG B := (Group.fg_iff_subgroup_fg B).mpr hB
  have : Group.IsFinitelyPresented B := presented_free B
  let d : B := ⟨b, mem_sup_left (ha hb)⟩
  refine present l r v t m d (fun K hk hx ↦ hgen K hk fun x h ↦ hx ⟨x, mem_sup_left (ha h)⟩)
    (fun _ ↦ rfl) rfl ?_
  intro Y _ f u hconj hp
  obtain ⟨H, hf, hs, h1⟩ := he Y (MulAut.conj u) f (fun a h ↦ (hconj ⟨a, h⟩).symm)
  have hd : (b, u ^ m) ∈ H := hp.symm ▸ hf d
  obtain ⟨K, hk, hu, hK⟩ := adjoin N t u H hs h1 b rfl hd
  exact ⟨K, fun x ↦ hk _ _ (hf x), hu, hK⟩

/--
Resolved true: by Feighn and Handel for infinite cyclic extensions (finitely
generated subgroups of mapping tori of injective free group endomorphisms are finitely presented,
Ann. of Math. 149 (1999), abstract) and an easier argument for finite cyclic extensions. Source: E.
I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.8 (G. Baumslag); resolution:
M. Feighn and M. Handel, Mapping tori of free group automorphisms are coherent, Ann. of Math. 149
(1999), 1061-1077, arXiv:math/9905209, abstract: a mapping torus of an injective free group
endomorphism has the property that its finitely generated subgroups are finitely presented; Kourovka
Archive, Problem 4.8
(Feighn-Handel for infinite cyclic extensions; an easier argument for finite cyclic ones),
https://arxiv.org/abs/math/9905209.
-/
public theorem freeByCyclicFinitelyPresented_holds : freeByCyclicFinitelyPresented := by
  intro G _ _ N _ _ _
  refine ⟨finitelyPresented N, ?_⟩
  intro H _
  let π := (QuotientGroup.mk' N).comp H.subtype
  let i : π.ker →* N := (H.subtype.comp π.ker.subtype).codRestrict N
    (fun x ↦ (QuotientGroup.eq_one_iff _).mp x.property)
  have hi : Function.Injective i := fun x y h ↦
    Subtype.ext (Subtype.ext (congrArg (fun n : N ↦ n.val) h))
  have : IsFreeGroup π.ker := IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hi).symm
  let e := QuotientGroup.quotientKerEquivRange π
  have : IsCyclic (H ⧸ π.ker) := isCyclic_of_injective (π.range.subtype.comp e.toMonoidHom)
    (π.range.subtype_injective.comp e.injective)
  exact finitelyPresented π.ker

end MathlibExt.GroupTheory.FreeByCyclicFinitelyPresentedKourovka4Problem8Wanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.TorsionQuotientFinitelyPresentedKourovka19Problem24

/-!
# Almost finitely presented groups that are not finitely presented (Kourovka Problem 6.35)

Kourovka Notebook Problem 6.35 (Yu. I. Merzlyakov; question of R. Bieri and R. Strebel) asks about
groups that are almost finitely presented over a ring `𝔬`. Such a group `G` has a presentation
`G = F ⧸ R` with `F` a finitely generated free group and the `𝔬G`-module `R ⧸ [R, R] ⊗ 𝔬` finitely
generated. Every finitely presented group is almost finitely presented over `ℤ`, and the problem
asks whether the converse holds. The target `almostFinitelyPresentedIsFinitelyPresented` is the
converse for `𝔬 = ℤ`. The relation module `R ⧸ [R, R]` is generated as a `ℤG`-module by the images
of a finite set `S ⊆ R` exactly when `R = ⟨⟨S⟩⟩ [R, R]`, and the target uses this form. A group
almost finitely presented over `ℤ` is almost finitely presented over every `𝔬`, so the refutation
`almostFinitelyPresentedIsFinitelyPresented_refuted` refutes the converse for every ring.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 6.35 (Yu. I.
Merzlyakov; question of R. Bieri and R. Strebel) (not read; unverified). UnsolvedMath record UM-00700380 (`KOU-6.35`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

## Proof outline

The Kourovka Archive cites the Bestvina–Brady groups, and the docstring of the main theorem cites
them too. This proof does not build those groups. It takes the Kourovka 19.24 result instead.

1. `existsFinitelyPresentedTorsionQuotientNotFinitelyPresented_holds` (Kourovka 19.24) gives a
   finitely presented `G` with `G ⧸ Tor(G)` not finitely presented. `Tor(G)` is the join of the
   normal closures of the elements of order prime to `2` and prime to `3`. So for some prime `p`
   the normal closure `N` of the elements of order prime to `p` is not finitely normally generated
   (`infinite_prime_to`).
2. From a finite generating set of `G` we build a finitely presented group `Base p s` of elementary
   matrix type. It has three diagonal copies of `G` and root elements `x i j` for `i ≠ j` in
   `Fin 3`. The relations make `x i j` have order `p` and satisfy the Steinberg commutator
   relations, and the diagonal copies act on the roots by conjugation.
3. For `g` of order prime to `p` the relators `rel i j g` compare the conjugate of `x i j` by the
   diagonal `g` with `x i j`. Their normal closure `K` is perfect (`Frame.perfect_relations`): the
   Steinberg relation makes `g ↦ rel i j g` multiplicative modulo `[K, K]`, so modulo `[K, K]` the
   image of `rel i j g` has order dividing both `p` and the order of `g`.
4. `K` is not finitely normally generated (`base_not_finite_kernel`). Any finitely many relators
   lie in the normal closure of relators built from a finite set `V ⊆ N`. Map `Base p s` to the
   elementary matrices over the group ring `(ZMod p)[G ⧸ ⟨⟨V⟩⟩]` (`MatrixModel.model`). There
   `rel 0 1 g` is trivial exactly when `g ∈ ⟨⟨V⟩⟩` (`MatrixModel.rel_model_iff`), so `N = ⟨⟨V⟩⟩`,
   a contradiction.
5. Since `K` is perfect, any finite presentation `F → Base p s` gives `F → Base p s ⧸ K` with
   kernel `R = ⟨⟨S⟩⟩ [R, R]`, so the quotient is almost finitely presented over `ℤ`. It is not
   finitely presented because `K` is not finitely normally generated (`quotient_counterexample`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AlmostFinitelyPresentedKourovka6Problem35Wanted

section Helpers

open Subgroup
open scoped commutatorElement

private theorem finite_normal_subsets {G : Type*} [Group G] (T : Set G)
    {S : Set G} (hS : S.Finite) (h : S ⊆ normalClosure T) :
    ∃ U : Finset T, S ⊆ normalClosure (Subtype.val '' (U : Set T)) := by
  classical
  let N (U : Finset T) := normalClosure (Subtype.val '' (U : Set T))
  have mono : Monotone N := fun _ _ huv => normalClosure_mono (Set.image_mono huv)
  have dir : Directed (· ≤ ·) N := fun U V =>
    ⟨U ∪ V, mono (Finset.subset_union_left), mono (Finset.subset_union_right)⟩
  have eq : normalClosure T = ⨆ U, N U := by
    have inst : (⨆ U, N U).Normal := by
      constructor
      intro x hx y
      obtain ⟨U, hx⟩ := (mem_iSup_of_directed dir).mp hx
      exact (le_iSup N U) ((inferInstance : (N U).Normal).conj_mem x hx y)
    apply le_antisymm
    · apply normalClosure_le_normal
      intro x hx
      exact (le_iSup N {⟨x, hx⟩}) (subset_normalClosure ⟨⟨x, hx⟩, by simp, rfl⟩)
    · exact iSup_le fun U => normalClosure_mono (by rintro _ ⟨u, -, rfl⟩; exact u.property)
  have aux (s : Finset G) (hs : (s : Set G) ⊆ normalClosure T) :
      ∃ U : Finset T, (s : Set G) ⊆ N U := by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅, by simp⟩
    | @insert x s hx ih =>
      obtain ⟨U, hU⟩ := ih (fun y hy => hs (Finset.mem_insert_of_mem hy))
      obtain ⟨V, hV⟩ := (mem_iSup_of_directed dir).mp (eq ▸ hs (Finset.mem_insert_self x s))
      refine ⟨U ∪ V, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨mono Finset.subset_union_right hV, fun y hy => mono Finset.subset_union_left (hU hy)⟩
  simpa only [Set.Finite.coe_toFinset] using aux hS.toFinset (by simpa using h)

private theorem finite_kernel {G : Type*} [Group G] [Group.IsFinitelyPresented G]
    {α : Type*} [Finite α] (f : FreeGroup α →* G) (hf : Function.Surjective f) :
    f.ker.IsFinitelyNormallyGenerated := by
  obtain ⟨n, g, hg, R, hR, eqR⟩ := Group.IsFinitelyPresented.out (G := G)
  let a : FreeGroup (Fin n) →* FreeGroup α := FreeGroup.lift fun j =>
    Function.surjInv hf (g (FreeGroup.of j))
  let b : FreeGroup α →* FreeGroup (Fin n) := FreeGroup.lift fun i =>
    Function.surjInv hg (f (FreeGroup.of i))
  have ha : f.comp a = g := by
    apply FreeGroup.ext_hom
    intro j
    simp [a, Function.surjInv_eq hf]
  have hb : g.comp b = f := by
    apply FreeGroup.ext_hom
    intro i
    simp [b, Function.surjInv_eq hg]
  let w (i : α) := FreeGroup.of i * (a (b (FreeGroup.of i)))⁻¹
  let T := a '' R ∪ Set.range w
  change ∃ S : Set (FreeGroup α), S.Finite ∧ normalClosure S = f.ker
  refine ⟨T, (hR.image a).union (Set.finite_range w), le_antisymm ?_ ?_⟩
  · apply normalClosure_le_normal
    rintro _ (⟨r, hr, rfl⟩ | ⟨i, rfl⟩)
    · exact (DFunLike.congr_fun ha r).trans (show r ∈ g.ker from eqR ▸ subset_normalClosure hr)
    · change f (w i) = 1
      simp [w, show ∀ y, f (a y) = g y from DFunLike.congr_fun ha,
        show ∀ x, g (b x) = f x from DFunLike.congr_fun hb]
  · let q := QuotientGroup.mk' (normalClosure T)
    have he : q = q.comp (a.comp b) := by
      apply FreeGroup.ext_hom
      intro i
      have hm := subset_normalClosure (show w i ∈ T from Or.inr ⟨i, rfl⟩)
      have hq : q (w i) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
      exact mul_inv_eq_one.mp (by simpa [w] using hq)
    have hrg : g.ker ≤ (q.comp a).ker := by
      rw [← eqR]
      apply normalClosure_le_normal
      intro r hr
      exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Or.inl ⟨r, hr, rfl⟩))
    intro x hx
    apply (QuotientGroup.eq_one_iff _).mp
    change q x = 1
    rw [he]
    exact hrg (show b x ∈ g.ker from (DFunLike.congr_fun hb x).trans hx)

private def primeTo (G : Type*) [Group G] (p : ℕ) : Set G :=
  {g | ∃ n : ℕ, p.Coprime n ∧ g ^ n = 1}

open MathlibExt.GroupTheory.TorsionQuotientFinitelyPresentedKourovka19Problem24Wanted in
private theorem infinite_prime_to :
    ∃ (G : Type) (_ : Group G) (_ : Group.IsFinitelyPresented G) (p : ℕ),
      p.Prime ∧ ¬ (normalClosure (primeTo G p)).IsFinitelyNormallyGenerated := by
  obtain ⟨G, hG, hfp, htor⟩ :=
    existsFinitelyPresentedTorsionQuotientNotFinitelyPresented_holds
  let _ := hG
  let _ := hfp
  classical
  by_contra! h
  apply htor
  apply Group.IsFinitelyPresented.quotient
  obtain ⟨S, hS, eS⟩ := h G hG hfp 2 Nat.prime_two
  obtain ⟨T, hT, eT⟩ := h G hG hfp 3 Nat.prime_three
  refine ⟨S ∪ T, hS.union hT, ?_⟩
  rw [normalClosure_union, eS, eT]
  apply le_antisymm
  · apply sup_le <;> apply normalClosure_mono
    · rintro g ⟨n, hn, hg⟩
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero (by
        intro e
        subst n
        simp at hn), hg⟩
    · rintro g ⟨n, hn, hg⟩
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero (by
        intro e
        subst n
        simp at hn), hg⟩
  · apply normalClosure_le_normal
    intro g hg
    let n := orderOf g
    let a := ordProj[2] n
    let b := ordCompl[2] n
    have hn : n ≠ 0 := hg.orderOf_pos.ne'
    have hab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self _ _
    have hb : Nat.Coprime 2 b := Nat.coprime_ordCompl Nat.prime_two hn
    have ha : Nat.Coprime 3 a := (show Nat.Coprime 3 2 by decide).pow_right _
    let U := normalClosure (primeTo G 2) ⊔ normalClosure (primeTo G 3)
    have hga : g ^ a ∈ U := (le_sup_left : normalClosure (primeTo G 2) ≤ U)
      (subset_normalClosure ⟨b, hb, by rw [← pow_mul, hab]; exact pow_orderOf_eq_one g⟩)
    have hgb : g ^ b ∈ U := (le_sup_right : normalClosure (primeTo G 3) ≤ U)
      (subset_normalClosure ⟨a, ha, by
        rw [← pow_mul, mul_comm b, hab]; exact pow_orderOf_eq_one g⟩)
    let q := QuotientGroup.mk' U
    have hqa : orderOf (q g) ∣ a := orderOf_dvd_iff_pow_eq_one.mpr (by
      rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hga)
    have hqb : orderOf (q g) ∣ b := orderOf_dvd_iff_pow_eq_one.mpr (by
      rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hgb)
    exact (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (show a.Coprime b from hb.pow_left _) hqa hqb))

private abbrev Index := Fin 3

private structure Frame (G H : Type*) [Group G] [Group H] (p : ℕ) where
  d : Index → G →* H
  x : Index → Index → H
  dd : ∀ i k, i ≠ k → ∀ g h, Commute (d i g) (d k h)
  dx : ∀ i j k, k ≠ i → k ≠ j → ∀ g, Commute (d k g) (x i j)
  shift : ∀ i j, i ≠ j → ∀ g, Commute (d i g * d j g) (x i j)
  pow : ∀ i j, i ≠ j → x i j ^ p = 1
  row : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Commute (x i j) (x i k)
  col : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Commute (x i k) (x j k)
  chain : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ⁅x i j, x j k⁆ = x i k

namespace Frame

variable {G H : Type*} [Group G] [Group H] {p : ℕ}

private def root (A : Frame G H p) (i j : Index) (g : G) : H := MulAut.conj (A.d i g) (A.x i j)

private theorem root_right (A : Frame G H p) {i j : Index} (hij : i ≠ j) (g : G) :
    root A i j g = MulAut.conj (A.d j g⁻¹) (A.x i j) := by
  have h := A.shift i j hij g
  have he := h.eq
  simp only [root]
  rw [MulAut.conj_apply, MulAut.conj_apply, map_inv, inv_inv]
  calc
    A.d i g * A.x i j * (A.d i g)⁻¹ =
        (A.d j g)⁻¹ * ((A.d i g * A.d j g) * A.x i j) *
          (A.d i g)⁻¹ := by
      rw [(A.dd i j hij g g).eq]
      group
    _ = _ := by rw [he, (A.dd i j hij g g).eq]; group

private theorem root_chain (A : Frame G H p) {i j k : Index} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k)
    (g h : G) : ⁅root A i j g, root A j k h⁆ = root A i k (g * h) := by
  rw [root_right A hjk]
  let B := MulAut.conj (A.d i g)
  let C := MulAut.conj (A.d k h⁻¹)
  have h₁ : C (A.x i j) = A.x i j := by
    rw [MulAut.conj_apply, (A.dx i j k hik.symm hjk.symm h⁻¹).eq]; group
  have h₂ : B (C (A.x j k)) = C (A.x j k) := by
    have hc := ((A.dd i k hik g h⁻¹).mul_right (A.dx j k i hij hik g)).mul_right
      (A.dd i k hik g h⁻¹).inv_right
    change A.d i g * (A.d k h⁻¹ * A.x j k * (A.d k h⁻¹)⁻¹) * (A.d i g)⁻¹ =
      A.d k h⁻¹ * A.x j k * (A.d k h⁻¹)⁻¹
    rw [hc.eq, mul_inv_cancel_right]
  calc
    _ = B (C ⁅A.x i j, A.x j k⁆) := by
      rw [map_commutatorElement, map_commutatorElement, h₁, h₂]; rfl
    _ = _ := by
      rw [A.chain i j k hij hik hjk, ← root_right A hik]
      simp [B, root, MulAut.conj_apply, map_mul, mul_assoc]

private theorem conjugates_commute {a b x y : H}
    (h : Commute x y) (ha : Commute a y) (hb : Commute b x) (hab : Commute a b) :
    Commute (MulAut.conj a x) (MulAut.conj b y) := by
  have hx : MulAut.conj b x = x := by rw [MulAut.conj_apply, hb.eq]; group
  have hy : MulAut.conj a (MulAut.conj b y) = MulAut.conj b y := by
    have hh := (hab.mul_right ha).mul_right hab.inv_right
    change a * (b * y * b⁻¹) * a⁻¹ = b * y * b⁻¹
    rw [hh.eq]; group
  simpa only [hx, hy] using (h.map (MulAut.conj b)).map (MulAut.conj a)

private theorem root_row (A : Frame G H p) {i j k : Index} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (g h : G) : Commute (root A i j g) (root A i k h) := by
  rw [root_right A hij, root_right A hik]
  exact conjugates_commute (A.row i j k hij hik hjk) (A.dx i k j hij.symm hjk _)
    (A.dx i j k hik.symm hjk.symm _) (A.dd j k hjk _ _)

private theorem root_col (A : Frame G H p) {i j k : Index} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (g h : G) : Commute (root A i k g) (root A j k h) :=
  conjugates_commute (A.col i j k hij hik hjk) (A.dx j k i hij hik _)
    (A.dx i k j hij.symm hjk _) (A.dd i j hij _ _)

private theorem third {i j : Index} (hij : i ≠ j) : ∃ k : Index, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

private theorem root_same (A : Frame G H p) {i j : Index} (hij : i ≠ j) (g h : G) :
    Commute (root A i j g) (root A i j h) := by
  obtain ⟨k, hik, hjk⟩ := third hij
  have eq := root_chain A hik hij hjk.symm h 1
  rw [mul_one] at eq
  rw [← eq, commutatorElement_def]
  have h₁ := root_row A hij hik hjk g h
  have h₂ := root_col A hik hij hjk.symm g 1
  exact ((h₁.mul_right h₂).mul_right h₁.inv_right).mul_right h₂.inv_right

private theorem root_pow (A : Frame G H p) {i j : Index} (hij : i ≠ j) (g : G) :
    root A i j g ^ p = 1 := by
  rw [root, ← map_pow, A.pow i j hij, map_one]

private def rel (A : Frame G H p) (i j : Index) (g : G) : H := root A i j 1 * (root A i j g)⁻¹

private theorem rel_pow (A : Frame G H p) {i j : Index} (hij : i ≠ j) (g : G) :
    rel A i j g ^ p = 1 := by
  rw [rel, (root_same A hij 1 g).inv_right.mul_pow, inv_pow, root_pow A hij, root_pow A hij]
  simp

private theorem rel_chain (A : Frame G H p) {i j k : Index} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k)
    (g h : G) :
    ⁅rel A i j g, rel A j k h⁆ =
      rel A i k g * rel A i k h * (rel A i k (g * h))⁻¹ := by
  have linL (a b c : H) (hab : Commute a ⁅b, c⁆) :
      ⁅a * b, c⁆ = ⁅b, c⁆ * ⁅a, c⁆ := by
    rw [commutatorElement_mul_left_eq_conj_mul, hab.eq]
    group
  have linR (a b c : H) (hbc : Commute b ⁅a, c⁆) :
      ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅a, b⁆, hbc.eq]
    group
  have invL (a b : H) (h : Commute a ⁅a, b⁆) : ⁅a⁻¹, b⁆ = ⁅a, b⁆⁻¹ := by
    rw [commutatorElement_inv_left, ← commutatorElement_inv, h.inv_left.inv_right.eq]
    group
  have invR (a b : H) (h : Commute b ⁅a, b⁆) : ⁅a, b⁻¹⁆ = ⁅a, b⁆⁻¹ := by
    rw [commutatorElement_inv_right, ← commutatorElement_inv, h.inv_left.inv_right.eq]
    group
  have cc := root_chain A hij hik hjk
  have cl (a b c : G) : Commute (root A i j a) (root A i k (b * c)) :=
    root_row A hij hik hjk _ _
  have cr (a b c : G) : Commute (root A j k a) (root A i k (b * c)) :=
    (root_col A hij hik hjk _ _).symm
  have hn (a b : G) : ⁅(root A i j a)⁻¹, root A j k b⁆ = (root A i k (a * b))⁻¹ := by
    rw [invL _ _ (by rw [cc]; exact cl _ _ _), cc]
  have hm (a b : G) : ⁅root A i j a, (root A j k b)⁻¹⁆ = (root A i k (a * b))⁻¹ := by
    rw [invR _ _ (by rw [cc]; exact cr _ _ _), cc]
  have hnn (a b : G) : ⁅(root A i j a)⁻¹, (root A j k b)⁻¹⁆ = root A i k (a * b) := by
    rw [invR _ _ (by rw [hn]; exact (cr _ _ _).inv_right), hn, inv_inv]
  rw [rel, rel, linL _ _ _ (by
    rw [linR _ _ _ (by rw [hnn]; exact cr _ _ _), hn, hnn]
    exact (cl _ _ _).inv_right.mul_right (cl _ _ _))]
  rw [linR _ _ _ (by rw [hnn]; exact cr _ _ _), hn, hnn,
    linR _ _ _ (by rw [hm]; exact (cr _ _ _).inv_right), cc, hm]
  simp only [one_mul, mul_one, rel, mul_inv_rev, inv_inv]
  have h₁ := (root_same A hik (g * h) h).inv_right.eq
  have h₂ := (root_same A hik 1 g).inv_right.eq
  have h₃ := (root_same A hik 1 (g * h)).eq
  simp only [mul_assoc]
  calc
    _ = root A i k 1 * ((root A i k g)⁻¹ * (root A i k (g * h) * (root A i k h)⁻¹)) := by
      rw [← mul_assoc (root A i k 1), h₂, mul_assoc]
      rw [← mul_assoc (root A i k (g * h)), ← h₃, mul_assoc]
    _ = _ := by
      rw [h₁]
      have hc : Commute (root A i k 1) ((root A i k h)⁻¹ * root A i k (g * h)) :=
        (root_same A hik 1 h).inv_right.mul_right (root_same A hik 1 (g * h))
      simp only [mul_right_inj]
      rw [← mul_assoc (root A i k h)⁻¹, ← mul_assoc, hc.eq, mul_inv_cancel_right]

private def relSet (A : Frame G H p) (T : Set G) : Set H :=
  {z | ∃ i j : Index, i ≠ j ∧ ∃ g ∈ T, z = rel A i j g}

private theorem perfect_relations (A : Frame G H p) :
    ⁅normalClosure (relSet A (primeTo G p)), normalClosure (relSet A (primeTo G p))⁆ =
      normalClosure (relSet A (primeTo G p)) := by
  let K := normalClosure (relSet A (primeTo G p))
  apply le_antisymm (Subgroup.commutator_le_self K)
  apply normalClosure_le_normal
  rintro _ ⟨i, j, hij, g, ⟨n, hn, hg⟩, rfl⟩
  obtain ⟨k, hik, hjk⟩ := third hij
  let q := QuotientGroup.mk' ⁅K, K⁆
  have mem (a b : Index) (hab : a ≠ b) (m : ℕ) : rel A a b (g ^ m) ∈ K :=
    subset_normalClosure ⟨a, b, hab, g ^ m,
      ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, hg, one_pow]⟩, rfl⟩
  have step (m : ℕ) : q (rel A i j (g ^ m)) * q (rel A i j g) =
      q (rel A i j (g ^ (m + 1))) := by
    have h := (QuotientGroup.eq_one_iff (N := ⁅K, K⁆) _).mpr (commutator_mem_commutator
      (mem i k hik m) (show rel A k j g ∈ K from by simpa using mem k j hjk.symm 1))
    rw [rel_chain A hik hij hjk.symm, ← pow_succ] at h
    apply mul_inv_eq_one.mp
    rw [← map_inv q, ← map_mul q, ← map_mul q]
    exact h
  have powers (m : ℕ) : q (rel A i j (g ^ m)) = q (rel A i j g) ^ m := by
    induction m with
    | zero => simp [rel]
    | succ m ih => rw [← step, ih, pow_succ]
  have hm : q (rel A i j g) ^ n = 1 := by rw [← powers, hg]; simp [rel]
  have hp : q (rel A i j g) ^ p = 1 := by rw [← map_pow, rel_pow A hij, map_one]
  exact (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hn
    (orderOf_dvd_iff_pow_eq_one.mpr hp) (orderOf_dvd_iff_pow_eq_one.mpr hm)))

end Frame

open Monoid.Coprod

private abbrev Raw (G : Type*) [Group G] :=
  Monoid.Coprod (Monoid.Coprod G G) (Monoid.Coprod G (FreeGroup (Index × Index)))

private def diagonalGen {G : Type*} [Group G] (i : Index) : G →* Raw G :=
  if i = 0 then inl.comp inl else if i = 1 then inl.comp inr else inr.comp inl

private def rootGen {G : Type*} [Group G] (i j : Index) : Raw G :=
  inr (inr (FreeGroup.of (i, j)))

private abbrev Pair := {q : Index × Index // q.1 ≠ q.2}
private abbrev Triple := {q : Index × Index × Index //
  q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2}
private abbrev Outside := {q : Index × Index × Index // q.2.2 ≠ q.1 ∧ q.2.2 ≠ q.2.1}

private def diagonalRel {G : Type*} [Group G] (i j : Index) (g h : G) : Raw G :=
  ⁅diagonalGen i g, diagonalGen j h⁆

private def outsideRel {G : Type*} [Group G] (i j k : Index) (g : G) : Raw G :=
  ⁅diagonalGen k g, rootGen i j⁆

private def balanceRel {G : Type*} [Group G] (i j : Index) (g : G) : Raw G :=
  ⁅diagonalGen i g * diagonalGen j g, rootGen i j⁆

private def chainRel (G : Type*) [Group G] (i j k : Index) : Raw G :=
  ⁅rootGen (G := G) i j, rootGen (G := G) j k⁆ * (rootGen (G := G) i k)⁻¹

private def baseRelations {G α : Type*} [Group G] (p : ℕ) (s : α → G) : Set (Raw G) :=
  Set.range (fun q : Pair × α × α => diagonalRel q.1.val.1 q.1.val.2 (s q.2.1) (s q.2.2)) ∪
  Set.range (fun q : Outside × α => outsideRel q.1.val.1 q.1.val.2.1 q.1.val.2.2 (s q.2)) ∪
  Set.range (fun q : Pair × α => balanceRel q.1.val.1 q.1.val.2 (s q.2)) ∪
  Set.range (fun q : Pair => rootGen (G := G) q.val.1 q.val.2 ^ p) ∪
  Set.range (fun q : Triple =>
    ⁅rootGen (G := G) q.val.1 q.val.2.1, rootGen (G := G) q.val.1 q.val.2.2⁆) ∪
  Set.range (fun q : Triple =>
    ⁅rootGen (G := G) q.val.1 q.val.2.2, rootGen (G := G) q.val.2.1 q.val.2.2⁆) ∪
  Set.range (fun q : Triple => chainRel G q.val.1 q.val.2.1 q.val.2.2)

private theorem baseRelations_finite {G α : Type*} [Group G] [Finite α] (p : ℕ) (s : α → G) :
    (baseRelations p s).Finite := by
  unfold baseRelations
  repeat apply Set.Finite.union
  all_goals exact Set.finite_range _

private abbrev Base {G α : Type*} [Group G] (p : ℕ) (s : α → G) :=
  Raw G ⧸ normalClosure (baseRelations p s)

private theorem commute_of_generates {G H α : Type*} [Group G] [Group H] {s : α → G}
    (hs : closure (Set.range s) = ⊤) (f : G →* H) (x : H)
    (h : ∀ a, Commute (f (s a)) x) (g : G) : Commute (f g) x := by
  have he : closure (Set.range s) ≤ (centralizer {x}).comap f := by
    apply (closure_le (K := (centralizer {x}).comap f)).mpr
    rintro _ ⟨a, rfl⟩
    exact mem_centralizer_singleton_iff.mpr (h a)
  exact mem_centralizer_singleton_iff.mp (he (hs ▸ mem_top g))

private def baseFrame {G α : Type*} [Group G] (p : ℕ) (s : α → G)
    (hs : closure (Set.range s) = ⊤) : Frame G (Base p s) p := by
  let R := baseRelations p s
  let q := QuotientGroup.mk' (normalClosure R)
  let d (i : Index) := q.comp (diagonalGen (G := G) i)
  let x (i j : Index) := q (rootGen i j)
  have kill {w : Raw G} (hw : w ∈ R) : q w = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure hw)
  have dd (i j : Index) (hij : i ≠ j) (g h : G) : Commute (d i g) (d j h) := by
    apply commute_of_generates hs (d i)
    intro a
    apply Commute.symm
    apply commute_of_generates hs (d j)
    intro b
    apply Commute.symm
    apply commutatorElement_eq_one_iff_commute.mp
    simpa only [d, MonoidHom.comp_apply, diagonalRel, map_commutatorElement] using
      kill (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(⟨(i, j), hij⟩, a, b), rfl⟩))))))
  refine ⟨d, x, dd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k hki hkj g
    apply commute_of_generates hs (d k)
    intro a
    apply commutatorElement_eq_one_iff_commute.mp
    simpa only [d, x, MonoidHom.comp_apply, outsideRel, map_commutatorElement] using
      kill (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(⟨(i, j, k), hki, hkj⟩, a), rfl⟩))))))
  · intro i j hij g
    let f : G →* Base p s :=
      { toFun := fun h => d i h * d j h
        map_one' := by simp
        map_mul' := fun a b => by
          simp only [map_mul, mul_assoc]
          rw [← mul_assoc (d j a), (dd i j hij b a).symm.eq, mul_assoc] }
    apply commute_of_generates hs f
    intro a
    apply commutatorElement_eq_one_iff_commute.mp
    simpa only [f, d, x, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply,
      balanceRel, map_commutatorElement, map_mul] using
      kill (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(⟨(i, j), hij⟩, a), rfl⟩)))))
  · intro i j hij
    simpa only [map_pow] using
      kill (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨(i, j), hij⟩, rfl⟩))))
  · intro i j k hij hik hjk
    apply commutatorElement_eq_one_iff_commute.mp
    simpa only [map_commutatorElement] using
      kill (Or.inl (Or.inl (Or.inr ⟨⟨(i, j, k), hij, hik, hjk⟩, rfl⟩)))
  · intro i j k hij hik hjk
    apply commutatorElement_eq_one_iff_commute.mp
    simpa only [map_commutatorElement] using
      kill (Or.inl (Or.inr ⟨⟨(i, j, k), hij, hik, hjk⟩, rfl⟩))
  · intro i j k hij hik hjk
    apply mul_inv_eq_one.mp
    simpa only [chainRel, map_mul, map_inv, map_commutatorElement] using
      kill (Or.inr ⟨⟨(i, j, k), hij, hik, hjk⟩, rfl⟩)

private def rawMap {G H : Type*} [Group G] [Group H] {p : ℕ} (B : Frame G H p) :
    Raw G →* H :=
  Monoid.Coprod.lift (Monoid.Coprod.lift (B.d 0) (B.d 1))
    (Monoid.Coprod.lift (B.d 2) (FreeGroup.lift fun ij => B.x ij.1 ij.2))

private theorem rawMap_diagonal {G H : Type*} [Group G] [Group H] {p : ℕ} (B : Frame G H p)
    (i : Index) (g : G) : rawMap B (diagonalGen i g) = B.d i g := by
  fin_cases i <;> simp [rawMap, diagonalGen]

private theorem rawMap_root {G H : Type*} [Group G] [Group H] {p : ℕ} (B : Frame G H p)
    (i j : Index) : rawMap B (rootGen i j) = B.x i j := by
  simp [rawMap, rootGen]

private def baseMap {G H α : Type*} [Group G] [Group H] {p : ℕ}
    (B : Frame G H p) (s : α → G) : Base p s →* H :=
  QuotientGroup.lift _ (rawMap B) (by
    apply normalClosure_le_normal
    intro r hr
    change rawMap B r = 1
    unfold baseRelations at hr
    rcases hr with (((((⟨⟨ij, a, b⟩, rfl⟩ | ⟨⟨ijk, a⟩, rfl⟩) |
      ⟨⟨ij, a⟩, rfl⟩) | ⟨ij, rfl⟩) | ⟨ijk, rfl⟩) | ⟨ijk, rfl⟩) | ⟨ijk, rfl⟩
    · simpa only [diagonalRel, map_commutatorElement, rawMap_diagonal] using
        (B.dd _ _ ij.property (s a) (s b)).commutator_eq
    · simpa only [outsideRel, map_commutatorElement, rawMap_diagonal, rawMap_root] using
        (B.dx _ _ _ ijk.property.1 ijk.property.2 (s a)).commutator_eq
    · simpa only [balanceRel, map_commutatorElement, map_mul, rawMap_diagonal, rawMap_root] using
        (B.shift _ _ ij.property (s a)).commutator_eq
    · simpa only [map_pow, rawMap_root] using B.pow _ _ ij.property
    · simpa only [map_commutatorElement, rawMap_root] using
        (B.row _ _ _ ijk.property.1 ijk.property.2.1 ijk.property.2.2).commutator_eq
    · simpa only [map_commutatorElement, rawMap_root] using
        (B.col _ _ _ ijk.property.1 ijk.property.2.1 ijk.property.2.2).commutator_eq
    · simp only [chainRel, map_mul, map_inv, map_commutatorElement, rawMap_root,
        B.chain _ _ _ ijk.property.1 ijk.property.2.1 ijk.property.2.2, mul_inv_cancel])

private theorem baseMap_rel {G H α : Type*} [Group G] [Group H] {p : ℕ}
    (B : Frame G H p) (s : α → G) (hs : closure (Set.range s) = ⊤)
    (i j : Index) (g : G) :
    baseMap B s ((baseFrame p s hs).rel i j g) = B.rel i j g := by
  simp only [Frame.rel, Frame.root, MulAut.conj_apply, map_mul, map_inv]
  have hd (k : Index) (h : G) : baseMap B s ((baseFrame p s hs).d k h) = B.d k h := by
    change rawMap B (diagonalGen k h) = _
    exact rawMap_diagonal B k h
  have hx : baseMap B s ((baseFrame p s hs).x i j) = B.x i j := by
    change rawMap B (rootGen i j) = _
    exact rawMap_root B i j
  rw [hd, hd, hx]

namespace MatrixModel

open Matrix

private abbrev Mat (R : Type*) := Matrix Index Index R

private theorem entries_mul {R : Type*} [Ring R] (i j : Index) (hij : i ≠ j) (a b : R) :
    (1 + single i j a : Mat R) * (1 + single i j b) = 1 + single i j (a + b) := by
  simp [Matrix.add_mul, Matrix.mul_add, hij.symm, single_add, add_assoc]

private def elementary {R : Type*} [Ring R] (i j : Index) (hij : i ≠ j) :
    Multiplicative R →* (Mat R)ˣ where
  toFun a :=
    { val := 1 + single i j a.toAdd
      inv := 1 + single i j (-a.toAdd)
      val_inv := by rw [entries_mul i j hij, add_neg_cancel, single_zero, add_zero]
      inv_val := by rw [entries_mul i j hij, neg_add_cancel, single_zero, add_zero] }
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (entries_mul i j hij a.toAdd b.toAdd).symm

private def e {R : Type*} [Ring R] (i j : Index) (a : R) : (Mat R)ˣ :=
  if h : i ≠ j then elementary i j h (Multiplicative.ofAdd a) else 1

private theorem e_val {R : Type*} [Ring R] {i j : Index} (hij : i ≠ j) (a : R) :
    (e i j a).val = 1 + single i j a := by simp [e, hij, elementary]

private def diagonalAt {G R : Type*} [Group G] [Ring R] (f : G →* R) (i : Index) :
    G →* (Mat R)ˣ where
  toFun g :=
    { val := diagonal fun k => if k = i then f g else 1
      inv := diagonal fun k => if k = i then f g⁻¹ else 1
      val_inv := by
        rw [diagonal_mul_diagonal]
        rw [diagonal_eq_one]
        funext k
        by_cases hk : k = i <;> simp [hk, ← map_mul]
      inv_val := by
        rw [diagonal_mul_diagonal]
        rw [diagonal_eq_one]
        funext k
        by_cases hk : k = i <;> simp [hk, ← map_mul] }
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by
    change diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    apply congrArg diagonal
    funext k
    by_cases hk : k = i <;> simp [hk])

private theorem commute_diagonal {R : Type*} [Ring R] {i j : Index} (a b : (Mat R)ˣ)
    (d : Index → R) (ha : a.val = diagonal d)
    (hb : b.val = 1 + single i j (1 : R)) (hd : d i = d j) : Commute a b := by
  change a * b = b * a
  apply Units.ext
  simp only [Units.val_mul, ha, hb]
  apply Matrix.ext
  intro k l
  rw [diagonal_mul, mul_diagonal]
  by_cases hki : i = k <;> by_cases hlj : j = l <;> by_cases hkl : k = l <;>
    simp_all [mul_add, add_mul]

private noncomputable def model {G Q : Type*} [Group G] [Group Q] (p : ℕ) (q : G →* Q) :
    Frame G ((Mat (MonoidAlgebra (ZMod p) Q))ˣ) p := by
  let f := (MonoidAlgebra.of (ZMod p) Q).comp q
  let d := diagonalAt f
  let x (i j : Index) := e i j (1 : MonoidAlgebra (ZMod p) Q)
  refine ⟨d, x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij g h
    change d i g * d j h = d j h * d i g
    apply Units.ext
    change diagonal _ * diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all
  · intro i j k hki hkj g
    by_cases hij : i = j
    · simp [x, e, hij]
    · exact commute_diagonal _ _ _ rfl (e_val hij _) (by simp [hki.symm, hkj.symm])
  · intro i j hij g
    apply commute_diagonal _ _ (fun k => (if k = i then f g else 1) *
      (if k = j then f g else 1)) (diagonal_mul_diagonal _ _) (e_val hij _)
    simp [hij, hij.symm]
  · intro i j hij
    change (e i j 1) ^ p = 1
    rw [e, dite_eq_left hij, ← map_pow]
    have hp : (p : MonoidAlgebra (ZMod p) Q) = 0 := by
      rw [← map_natCast (MonoidAlgebra.singleOneRingHom :
        ZMod p →+* MonoidAlgebra (ZMod p) Q), ZMod.natCast_self, map_zero]
    rw [show Multiplicative.ofAdd (1 : MonoidAlgebra (ZMod p) Q) ^ p = 1 from
      congrArg Multiplicative.ofAdd (by simpa using hp), map_one]
  · intro i j k hij hik _
    change x i j * x i k = x i k * x i j
    apply Units.ext
    simp [x, e_val, hij, hik, hij.symm, hik.symm, Matrix.add_mul, Matrix.mul_add]
    abel
  · intro i j k _ hik hjk
    change x i k * x j k = x j k * x i k
    apply Units.ext
    simp [x, e_val, hik, hjk, hik.symm, hjk.symm, Matrix.add_mul, Matrix.mul_add]
    abel
  · intro i j k hij hik hjk
    have h : x i j * x j k = x i k * (x j k * x i j) := by
      apply Units.ext
      simp only [Units.val_mul, x, e_val hij, e_val hik, e_val hjk, Matrix.add_mul,
        Matrix.mul_add, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne,
        hik.symm, hjk.symm, ne_eq, not_false_eq_true, mul_one, one_mul, add_zero]
      abel
    rw [commutatorElement_def, h]
    group

private theorem root_model {G Q : Type*} [Group G] [Group Q] (p : ℕ)
    (q : G →* Q) {i j : Index} (hij : i ≠ j) (g : G) :
    (model p q).root i j g = e i j (MonoidAlgebra.of (ZMod p) Q (q g)) := by
  let f := (MonoidAlgebra.of (ZMod p) Q).comp q
  rw [Frame.root, MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  change diagonalAt f i g * e i j 1 = e i j (f g) * diagonalAt f i g
  apply Units.ext
  simp only [Units.val_mul, e_val hij]
  apply Matrix.ext
  intro a b
  rw [show (diagonalAt f i g).val = diagonal (fun k => if k = i then f g else 1) from rfl,
    diagonal_mul, mul_diagonal]
  by_cases ha : i = a <;> by_cases hb : j = b <;> by_cases hab : a = b <;>
    first | simp_all [Ne.symm hab] | simp_all

private theorem rel_model_iff {G Q : Type*} [Group G] [Group Q] {p : ℕ} (hp : p.Prime)
    (q : G →* Q) {i j : Index} (hij : i ≠ j) (g : G) :
    (model p q).rel i j g = 1 ↔ q g = 1 := by
  let _ : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  rw [Frame.rel, mul_inv_eq_one, root_model p q hij, root_model p q hij, map_one, map_one]
  constructor
  · intro h
    have hv := congrArg (fun u : (Mat (MonoidAlgebra (ZMod p) Q))ˣ => u.val i j) h
    simp only [e_val hij, Matrix.add_apply, Matrix.one_apply, hij, ite_false,
      Matrix.single_apply_same, zero_add] at hv
    exact MonoidAlgebra.of_injective (by simpa only [map_one] using hv.symm)
  · intro h
    rw [h, map_one]

end MatrixModel

private theorem base_not_finite_kernel {G α : Type} [Group G] (p : ℕ) (hp : p.Prime)
    (hinf : ¬(normalClosure (primeTo G p)).IsFinitelyNormallyGenerated)
    (s : α → G) (hs : closure (Set.range s) = ⊤) :
    ¬ (normalClosure ((baseFrame p s hs).relSet (primeTo G p))).IsFinitelyNormallyGenerated := by
  classical
  let A := baseFrame p s hs
  let T := A.relSet (primeTo G p)
  rintro ⟨S, hS, hST⟩
  obtain ⟨U, hU⟩ := finite_normal_subsets T hS (by
    rw [← hST]
    exact subset_normalClosure)
  have hex (u : T) : ∃ g ∈ primeTo G p, ∃ i j : Index, i ≠ j ∧ u.val = A.rel i j g := by
    obtain ⟨i, j, hij, g, hg, he⟩ := u.property
    exact ⟨g, hg, i, j, hij, he⟩
  choose g hg hroot using hex
  let V := g '' (U : Set T)
  let M := normalClosure V
  let q := QuotientGroup.mk' M
  let f := baseMap (MatrixModel.model p q) s
  have hf (u : T) (hu : u ∈ U) : f u.val = 1 := by
    obtain ⟨i, j, hij, h⟩ := hroot u
    rw [h, baseMap_rel, MatrixModel.rel_model_iff hp q hij]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure ⟨u, hu, rfl⟩)
  have hSker : normalClosure T ≤ f.ker := by
    rw [← hST]
    apply normalClosure_le_normal
    exact hU.trans (normalClosure_le_normal (by rintro _ ⟨u, hu, rfl⟩; exact hf u hu))
  apply hinf
  refine ⟨V, U.finite_toSet.image g, le_antisymm (normalClosure_mono ?_) ?_⟩
  · rintro _ ⟨u, -, rfl⟩
    exact hg u
  · apply normalClosure_le_normal
    intro a ha
    have hm : A.rel 0 1 a ∈ f.ker :=
      hSker (subset_normalClosure ⟨0, 1, by decide, a, ha, rfl⟩)
    change f (A.rel 0 1 a) = 1 at hm
    rw [baseMap_rel, MatrixModel.rel_model_iff hp q (by decide)] at hm
    exact (QuotientGroup.eq_one_iff _).mp hm

private theorem quotient_counterexample {P : Type} [Group P] [Group.IsFinitelyPresented P]
    (K : Subgroup P) [K.Normal] (hper : ⁅K, K⁆ = K)
    (hinf : ¬K.IsFinitelyNormallyGenerated) :
    ∃ (n : ℕ) (f : FreeGroup (Fin n) →* P ⧸ K), Function.Surjective f ∧
      (∃ S : Finset (FreeGroup (Fin n)),
        f.ker = normalClosure (S : Set (FreeGroup (Fin n))) ⊔ ⁅f.ker, f.ker⁆) ∧
      ¬ Group.IsFinitelyPresented (P ⧸ K) := by
  obtain ⟨n, π, hπ, S, hS, hSker⟩ := Group.IsFinitelyPresented.out (G := P)
  let f := (QuotientGroup.mk' K).comp π
  have hfs : Function.Surjective f := (QuotientGroup.mk'_surjective K).comp hπ
  have hr : f.ker = K.comap π := by rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  have hm : f.ker.map π = K := by rw [hr, map_comap_eq_self_of_surjective hπ]
  refine ⟨n, f, hfs, ⟨hS.toFinset, ?_⟩, ?_⟩
  · rw [Set.Finite.coe_toFinset, hSker]
    have e : (⁅f.ker, f.ker⁆).map π = K := by rw [map_commutator, hm, hper]
    rw [sup_comm, ← comap_map_eq, e, hr]
  · intro h
    apply hinf
    rw [← hm]
    exact (finite_kernel f hfs).map hπ

end Helpers

/-- Kourovka 6.35 (R. Bieri, R. Strebel; Yu. I. Merzlyakov): every group that is almost finitely
presented over `ℤ` is finitely presented. `G = F ⧸ R` with `F` free of finite rank is almost
finitely presented over `ℤ` when the relation module `R ⧸ [R, R]` is a finitely generated
`ℤG`-module, i.e. `R = ⟨⟨S⟩⟩ [R, R]` for a finite set `S`. -/
def almostFinitelyPresentedIsFinitelyPresented : Prop :=
  ∀ (G : Type) [Group G] (n : ℕ) (φ : FreeGroup (Fin n) →* G), Function.Surjective φ →
    (∃ S : Finset (FreeGroup (Fin n)),
      φ.ker = Subgroup.normalClosure (S : Set (FreeGroup (Fin n))) ⊔ ⁅φ.ker, φ.ker⁆) →
    Group.IsFinitelyPresented G

/--
Resolved false: the Kourovka Archive answers 6.35 "No, it is not true", citing Bestvina and Brady
(1997), whose groups of type `FP` over `ℤ` that are not finitely presented are almost finitely
presented over `ℤ` (hence over every ring). Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved
Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of
Solved Problems, Problem 6.35 (Yu. I. Merzlyakov; question of R. Bieri and R. Strebel) (not read; unverified); resolution:
M. Bestvina and N. Brady, Morse theory and finiteness properties of groups, Invent. Math. 129, no. 3
(1997), 445-470, Main Theorem: for a finite flag complex L the kernel H_L of the right-angled Artin
group G_L → ℤ is of type FP(R) if and only if L is R-acyclic and is finitely presented if and only
if L is simply connected, so an acyclic flag complex that is not simply connected gives a group of
type FP over ℤ (in particular FP₂, i.e. almost finitely presented over ℤ) that is not finitely
presented (zbMATH review Zbl 0888.20021); Kourovka Archive, Problem 6.35: No, it is not true
(Bestvina, Brady), https://doi.org/10.1007/s002220050168.
-/
public theorem almostFinitelyPresentedIsFinitelyPresented_refuted :
    ¬ almostFinitelyPresentedIsFinitelyPresented
 := by
  intro h
  obtain ⟨G, hG, hfp, p, hp, hinf⟩ := infinite_prime_to
  let _ := hG
  let _ := hfp
  obtain ⟨n, π, hπ, -⟩ := Group.IsFinitelyPresented.out (G := G)
  let s : Fin n → G := π ∘ FreeGroup.of
  have hs : Subgroup.closure (Set.range s) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of,
      ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hπ]
  let _ : Group.IsFinitelyPresented (Base p s) :=
    Group.IsFinitelyPresented.quotient _
      ⟨_, baseRelations_finite p s, rfl⟩
  obtain ⟨m, f, hf, hrel, hnp⟩ := quotient_counterexample _
    (baseFrame p s hs).perfect_relations (base_not_finite_kernel p hp hinf s hs)
  exact hnp (h _ m f hf hrel)

end MathlibExt.GroupTheory.AlmostFinitelyPresentedKourovka6Problem35Wanted

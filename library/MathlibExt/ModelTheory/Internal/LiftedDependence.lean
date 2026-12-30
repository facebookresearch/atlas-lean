/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.FreeRelativeRank
public import MathlibExt.ModelTheory.Internal.TupleProbe
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.ModelTheory.Internal.BoundedDependence

/-! # Lifting a bounded relation past finitely many exceptional exponents -/

@[expose] public section

namespace Palette.Internal.Diagram
open Monoid Merz
variable {r m n : ℕ} {I : Type}

/-- Relabel the syllables in the reduced representative, allowing free indeterminates. -/
noncomputable def mark (R : Fin r → C → Formal r n) (x : F r) := pr R (word x)

/-- Inverse pairs match and every protected syllable retains its original value. -/
def Admissible (E : Finset C) (R : Fin r → C → Formal r n) : Prop :=
  (∀ i a, R i a⁻¹ = (R i a)⁻¹) ∧ ∀ i a, a ∈ E → R i a = base r n (atom i a)

private lemma shrink {R : Fin r → C → Formal r n} {E E' : Finset C}
    (h : Admissible E R) (he : E' ⊆ E) : Admissible E' R :=
  ⟨h.1,fun i a ha => h.2 i a (he ha)⟩

/-- Three fixed syllable values suffice to respect a product. -/
private lemma one_product [Nonempty (Fin r)] (x y : F r) :
    ∃ E : Finset C, E.card ≤ 3 ∧ ∀ n (R : Fin r → C → Formal r n), Admissible E R →
      mark R (x*y) = mark R x * mark R y := by
  obtain ⟨i,a,b,h⟩ := syl_mul (freeGroupEquivCoprodI x) (freeGroupEquivCoprodI y)
  refine ⟨{a,b,a*b},Finset.card_le_three,fun n R hr => ?_⟩
  unfold mark word
  rw [map_mul]
  apply h _ R hr.1
  rw [hr.2 i (a*b) (by simp),hr.2 i a (by simp),hr.2 i b (by simp)]
  simp [atom,zpow_add]

/-- Protecting the alphabet of a word fixes that word in the old factor. -/
private lemma fixed (x : F r) : ∃ E : Finset C, E.card ≤ size x ∧
    ∀ n (R : Fin r → C → Formal r n), Admissible E R → mark R x = base r n x := by
  refine ⟨((word x).map Sigma.snd).toFinset, le_rfl, fun n R hr => ?_⟩
  conv_rhs => rw [← eval_word x,eval,map_pr]
  exact pr_congr fun t ht => hr.2 _ _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩))

/-- Protecting a bounded number of syllables lets the marking commute with a fixed word map. -/
private lemma on_vars [Nonempty (Fin r)] (w : F m) :
    ∃ b : ℕ, ∀ x : Fin m → F r, ∃ E : Finset C, E.card ≤ b ∧
      ∀ n (R : Fin r → C → Formal r n), Admissible E R →
        FreeGroup.lift (mark R ∘ x) w = mark R (FreeGroup.lift x w) := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0,fun x => ⟨∅,by simp,fun n R _ => by simp [mark,pr]⟩⟩
  | of i => exact ⟨0,fun x => ⟨∅,by simp,fun n R _ => by simp⟩⟩
  | inv_of i =>
    refine ⟨3,fun x => ?_⟩
    obtain ⟨E,he,h⟩ := one_product (x i) (x i)⁻¹
    refine ⟨E,he,fun n R hr => ?_⟩
    have e := h _ _ hr
    rw [mul_inv_cancel,show mark R 1 = 1 by simp [mark,pr]] at e
    simpa using inv_eq_of_mul_eq_one_right e.symm
  | mul a b ih ih' =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := ih'
    refine ⟨k+l+3,fun x => ?_⟩
    obtain ⟨E,hE,e⟩ := hk x
    obtain ⟨F,hF,f⟩ := hl x
    obtain ⟨G,hG,g⟩ := one_product (FreeGroup.lift x a) (FreeGroup.lift x b)
    refine ⟨E ∪ F ∪ G,?_,fun n R hr => ?_⟩
    · have := Finset.card_union_le E F
      exact (Finset.card_union_le _ _).trans (by omega)
    · rw [map_mul,map_mul,g _ _ (shrink hr (Finset.subset_union_right)),
        e _ _ (shrink hr (Finset.subset_union_left.trans Finset.subset_union_left)),
        f _ _ (shrink hr (Finset.subset_union_right.trans Finset.subset_union_left))]

private def factor (f : F r → F r) (p : Σ i, Part r m i) : Formal r m :=
  match p with
  | ⟨false,a⟩ => base r m (f a)
  | ⟨true,b⟩ => vars r m b

private lemma list_form (f : F r → F r) (g : Formal r m) :
    changeBase f g = ((syl g).map (factor f)).prod := by
  unfold changeBase pr
  congr 1
  apply List.map_congr_left
  rintro ⟨i,a⟩ _
  cases i <;> rfl

private lemma move_list [Nonempty (Fin r)] (l : List (Σ i, Part r m i)) (B : ℕ) :
    ∃ b : ℕ, ∀ f : F r → F r, (∀ a, size (f a) ≤ B) → ∀ x : Fin m → F r,
      ∃ E : Finset C, E.card ≤ b ∧ ∀ n (R : Fin r → C → Formal r n), Admissible E R →
        substHom (base r n) (mark R ∘ x) (l.map (factor f)).prod =
          mark R (specialize x (l.map (factor f)).prod) := by
  induction l with
  | nil => exact ⟨0,fun _ _ _ => ⟨∅,by simp,fun _ _ _ => by simp [mark,pr]⟩⟩
  | cons p l ih =>
    have single : ∃ b : ℕ, ∀ f : F r → F r, (∀ a, size (f a) ≤ B) → ∀ x : Fin m → F r,
        ∃ E : Finset C, E.card ≤ b ∧ ∀ n (R : Fin r → C → Formal r n), Admissible E R →
          substHom (base r n) (mark R ∘ x) (factor f p) =
            mark R (specialize x (factor f p)) := by
      rcases p with ⟨i,a⟩
      cases i
      · refine ⟨B,fun f hf x => ?_⟩
        obtain ⟨E,hE,e⟩ := fixed (f a)
        exact ⟨E,hE.trans (hf a),fun n R hr => by simp [factor,e n R hr]⟩
      · obtain ⟨b,hb⟩ := on_vars (r := r) (m := m) a
        refine ⟨b,fun _ _ x => ?_⟩
        obtain ⟨E,hE,e⟩ := hb x
        refine ⟨E,hE,fun n R hr => ?_⟩
        rw [factor,substHom,vars,CoprodI.lift_of,specialize,CoprodI.lift_of]
        exact e _ _ hr
    obtain ⟨k,hk⟩ := single
    obtain ⟨j,hj⟩ := ih
    refine ⟨k+j+3,fun f hf x => ?_⟩
    obtain ⟨E,hE,e⟩ := hk f hf x
    obtain ⟨F,hF,t⟩ := hj f hf x
    obtain ⟨G,hG,g⟩ := one_product (specialize x (factor f p))
      (specialize x (l.map (factor f)).prod)
    refine ⟨E ∪ F ∪ G,?_,fun n R hr => ?_⟩
    · have := Finset.card_union_le E F
      exact (Finset.card_union_le _ _).trans (by omega)
    · rw [List.map_cons,List.prod_cons,map_mul,map_mul,g _ _ (shrink hr Finset.subset_union_right),
        e _ _ (shrink hr (Finset.subset_union_left.trans Finset.subset_union_left)),
        t _ _ (shrink hr (Finset.subset_union_right.trans Finset.subset_union_left))]

/-- A bounded independent test tuple reaches every tuple lacking a persistent relation. -/
private theorem generic_lifts (hr : 2 ≤ r) (M m : ℕ) (I : Type) [Finite I] :
    ∃ b : ℕ, ∀ u : I → C, ∃ y : Fin m → F r, (∀ i, size (y i) ≤ 2 * (3 * M + 1) + 1) ∧
      ∀ x : Fin m → F r, ¬ Reach M u y x → ∃ E : Finset C, E.card ≤ b ∧
      ∀ n (R : Fin r → C → Formal r n), Admissible E R →
        ¬ Function.Injective (substHom (base r n) (mark R ∘ x)) := by
  classical
  let _ : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  obtain ⟨B,D,hD,H⟩ := generic_tuple hr M m I
  let _ := hD.fintype
  choose b hb using fun g : D => move_list (syl g.val) B
  refine ⟨∑ g, b g,fun u => ?_⟩
  obtain ⟨y,hy,hreach⟩ := H u
  refine ⟨y,hy,fun x hx => ?_⟩
  obtain ⟨g,hg,hne,f,hf,hB,he⟩ := not_not.mp (mt (hreach x) hx)
  let i : D := ⟨g,hg⟩
  obtain ⟨E,hE,h⟩ := hb i f hB x
  have hle : b i ≤ ∑ g, b g := Finset.single_le_sum (f := b)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨E,hE.trans hle,fun n R hR hinj => ?_⟩
  apply changeBase_ne hf hne
  apply hinj
  have he' := h n R hR
  change substHom (base r n) (mark R ∘ x) ((syl g).map (factor f)).prod =
    mark R (specialize x ((syl g).map (factor f)).prod) at he'
  rw [← list_form,he,show mark R 1 = 1 by simp [mark,pr]] at he'
  rw [he',map_one]

/-- For `r ≥ 2`, if a minimal tuple is wide, then all its markings that protect a suitable set of
bounded size satisfy a nontrivial relation over the coefficients. -/
theorem lift_rigid (hr : 2 ≤ r) (M m : ℕ) (I : Type) [Finite I] :
    ∃ b : ℕ, ∀ (u : I → C) (x : Fin m → F r), Rigid M u x →
      m * (2 * (3 * M + 1) + 1) < cost x → ∃ E : Finset C, E.card ≤ b ∧
      ∀ n (R : Fin r → C → Formal r n), Admissible E R →
        ¬ Function.Injective (substHom (base r n) (mark R ∘ x)) := by
  obtain ⟨b,hb⟩ := generic_lifts hr M m I
  refine ⟨b,fun u x hx hc => ?_⟩
  obtain ⟨y,hy,h⟩ := hb u
  apply h x
  intro hr
  apply (not_le.mpr hc)
  exact (hx _ hr).trans (by
    simpa [cost] using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hy i)))

end Palette.Internal.Diagram

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.CoefficientDiagram
public import MathlibExt.ModelTheory.Internal.TupleProbe
import Mathlib.Data.Set.Finite.Lattice
import MathlibExt.ModelTheory.Internal.IndependentMarkers

/-! # Bounded algebraic dependence of minimal simultaneous probes -/

@[expose] public section

namespace Palette.Internal.Diagram
open Merz Monoid
variable {r m M : ℕ} {I J : Type}

/-- A nontrivial formal relation from a fixed family, with coefficients of bounded width. -/
def Dependent (B : ℕ) (D : Set (Formal r m)) (x : Fin m → F r) : Prop :=
  ∃ g ∈ D, g ≠ 1 ∧ ∃ f : F r → F r, Good f ∧ (∀ a, size (f a) ≤ B) ∧
    specialize x (changeBase f g) = 1

private lemma table_map {v : J → F r} (u : I → C) (y x : Fin m → F r)
    (L : F r → Formal r m) (hL : ∀ a, specialize y (L a) = a)
    (hc : ∀ a, Covers u a → L a = base r m a) (hs : ∀ i, L (y i) = sym r i)
    (p : J → F r) (hp : ∀ i, Covers u (v i) → p i = v i)
    (w : J → Formal r m) (hw : Extends p (L ∘ v) w)
    (hne : ∀ i, w i ≠ 1 → specialize x (w i) ≠ 1) :
    ∃ T : F r → F r, T 1 = 1 ∧ (∀ a, a ≠ 1 → T a ≠ 1) ∧
      (∀ a, Covers u a → T a = a) ∧
      (∀ i j k, L (v i) * L (v j) = L (v k) → T (v i) * T (v j) = T (v k)) ∧
      (∀ i j, v i = y j → T (v i) = x j) := by
  classical
  let T := fun a => if h : a ∈ Set.range v then specialize x (w h.choose) else a
  have hT : ∀ i, T (v i) = specialize x (w i) := by
    intro i
    have h : v i ∈ Set.range v := ⟨i,rfl⟩
    unfold T
    rw [dite_eq_left h, hw.2.1 h.choose i (congrArg L h.choose_spec)]
  have hfix : ∀ a, Covers u a → T a = a := by
    intro a ha
    by_cases h : a ∈ Set.range v
    · obtain ⟨i,rfl⟩ := h
      rw [hT,hw.2.2.2.1 i (by rw [Function.comp_apply, hc _ ha,hp i ha]),
        specialize_base,hp i ha]
    · exact dite_eq_right h
  have h1 : Covers u (1 : F r) := ⟨[],⟨by simp [label],List.isChain_nil⟩,rfl⟩
  refine ⟨T,hfix _ h1,?_,hfix,?_,?_⟩
  · intro a ha
    by_cases h : a ∈ Set.range v
    · obtain ⟨i,rfl⟩ := h
      rw [hT]
      apply hne i
      apply hw.1 i
      intro h
      exact ha ((hL _).symm.trans ((congrArg (specialize y) h).trans (map_one _)))
    · rwa [show T a = a from dite_eq_right h]
  · intro i j k he
    rw [hT,hT,hT,← map_mul,hw.2.2.1 i j k he]
  · intro i j he
    rw [hT,hw.2.2.2.2 i j (by rw [Function.comp_apply,he,hs]),specialize_sym]

private abbrev Idx (M m : ℕ) := Fin m ⊕ More M

private lemma enumerate (y : Fin m → F r) (S : List (F r × F r)) (hS : S.length ≤ M) :
    ∃ v : Idx M m → F r, (∀ i, ∃ j, v j = y i) ∧
      ∀ q ∈ S, ∃ i j k, v i = q.1 ∧ v j = q.2 ∧ v k = q.1 * q.2 := by
  let t := fun i : Fin M => S[i.val]?.getD (1,1)
  let v : Idx M m → F r := Sum.elim y (fun i => ![(t i.1).1,(t i.1).2,(t i.1).1 * (t i.1).2] i.2)
  refine ⟨v,fun i => ⟨.inl i,rfl⟩,?_⟩
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hq
  let j : Fin M := ⟨i,hi.trans_le hS⟩
  have h : t j = S[i] := by simp [t,j,hi]
  exact ⟨.inr (j,0),.inr (j,1),.inr (j,2),by simp [v,h]⟩

/-- For `r ≥ 2`, some tuple of bounded width, depending on the palette, reaches every tuple that
satisfies no equation of finitely many types with coefficients of bounded width. -/
theorem generic_tuple (hr : 2 ≤ r) (M m : ℕ) (I : Type) [Finite I] :
    ∃ (B : ℕ) (D : Set (Formal r m)), D.Finite ∧ ∀ u : I → C, ∃ y : Fin m → F r,
      (∀ i, size (y i) ≤ 2 * (3 * M + 1) + 1) ∧
        ∀ x : Fin m → F r, ¬ Dependent B D x → Reach M u y x := by
  classical
  let _ : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  obtain ⟨B,D,hD,h⟩ := finite_diagrams (r := r) m (Idx M m) I
  let E := ⋃ w ∈ D, Set.range w
  have hE : E.Finite := hD.biUnion (fun w _ => Set.finite_range w)
  refine ⟨B,E,hE,fun u => ?_⟩
  obtain ⟨y,hy,hh⟩ := test_words hr M m u
  refine ⟨y,hy,fun x hx S hS => ?_⟩
  obtain ⟨L,hL,hc,hs,hprod⟩ := hh S hS
  obtain ⟨v,hv,hq⟩ := enumerate y S hS
  let p := fun i => if Covers u (v i) then v i else 1
  have hp : ∀ i, Covers u (p i) := by
    intro i; unfold p; split
    · assumption
    · exact ⟨[],⟨by simp [label],List.isChain_nil⟩,rfl⟩
  obtain ⟨w,hw,f,hf,hsize,he⟩ := h u p hp (L ∘ v)
  have hn : ∀ i, changeBase f (w i) ≠ 1 → specialize x (changeBase f (w i)) ≠ 1 := by
    intro i hi eq
    have h0 : w i ≠ 1 := by
      intro hwi
      rw [hwi,changeBase,
        syl_one] at hi
      exact hi rfl
    exact hx ⟨w i,Set.mem_iUnion₂.mpr ⟨w,hw,Set.mem_range_self i⟩,h0,f,hf,hsize,eq⟩
  obtain ⟨T,h1,hne,hfix,hm,ht⟩ := table_map (v := v) u y x L hL hc hs p
    (fun i h => ite_eq_left h) _ he hn
  refine ⟨T,h1,hne,?_,hfix,?_⟩
  · intro q hmem
    obtain ⟨i,j,k,hi,hj,hk⟩ := hq q hmem
    unfold Resp
    rw [← hk,← hi,← hj]
    exact (hm i j k (by rw [hi,hj,hk]; exact (hprod q hmem).symm)).symm
  · funext j
    obtain ⟨i,hij⟩ := hv j
    rw [Function.comp_apply,← hij,ht i j hij]

end Palette.Internal.Diagram

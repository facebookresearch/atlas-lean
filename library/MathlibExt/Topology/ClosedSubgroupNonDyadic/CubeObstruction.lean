/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Separation.Hausdorff
import MathlibExt.SetTheory.InfinitaryCombinatorics.DeltaSystemLemma

/-!
# An obstruction to encoding colorings on a Cantor cube

Fixing the bits used by the color comparisons leaves a cube, not just a closed subspace.
On each such fiber the delta-system lemma rules out uncountably many disjoint nonempty tests.
-/

open Set Cardinal

namespace ClosedSubgroupNonDyadic

variable {κ A J : Type}

private lemma support {U : Set (κ → Bool)} (h : IsClopen U) :
    ∃ s : Finset κ, ∀ x ∈ U, ∀ y, EqOn x y s → y ∈ U := by
  let V (i : κ) : Set ((κ → Bool) × (κ → Bool)) := {p | p.1 i ≠ p.2 i}
  have ho (i : κ) : IsOpen (V i) :=
    (isClosed_eq ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp continuous_snd)).isOpen_compl
  have hc : U ×ˢ Uᶜ ⊆ ⋃ i, V i := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hne : x ≠ y := fun e => hy (e ▸ hx)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact mem_iUnion.mpr ⟨i, hi⟩
  have hprod := h.isClosed.isCompact.prod h.isOpen.isClosed_compl.isCompact
  obtain ⟨s, hs⟩ := hprod.elim_finite_subcover V ho hc
  refine ⟨s, fun x hx y hxy => ?_⟩
  by_contra hy
  obtain ⟨i, hi, hne⟩ := mem_iUnion₂.mp (hs (a := (x, y)) ⟨hx, hy⟩)
  exact hne (hxy hi)

private lemma missing_color [Uncountable A] (S : Set κ) (x : κ → Bool)
    (E : A → Set (κ → Bool)) (hE : ∀ a, IsClopen (E a))
    (hd : ∀ y, EqOn x y S → ∀ a b, y ∈ E a → y ∈ E b → a = b) :
    ∃ a, ∀ y, EqOn x y S → y ∉ E a := by
  classical
  by_contra! h
  choose w hw he using h
  choose s hs using fun a => support (hE a)
  obtain ⟨T, -, hT, r, hr⟩ := exists_uncountable_isDeltaSystem_indexed s not_countable_univ
  let bits (a : A) (i : r) := w a i
  apply hT
  apply Set.Finite.countable
  refine Set.Finite.of_injOn (f := bits) (mapsTo_univ _ _) ?_ finite_univ
  intro a ha b hb hab
  by_contra hne
  let y := (s a : Set κ).piecewise (w a) (w b)
  have hy : EqOn x y S := by
    intro i hi
    simp only [y, Set.piecewise]
    split
    · exact hw a hi
    · exact hw b hi
  apply hne
  refine hd y hy a b (hs a _ (he a) _ ?_) (hs b _ (he b) _ ?_)
  · intro i hi
    simp [y, hi]
  · intro i hi
    by_cases hi' : i ∈ (s a : Set κ)
    · have hir : i ∈ (r : Set κ) := (hr ha hb hne) ▸ (show i ∈ (s a : Set κ) ∩ ↑(s b) from
        ⟨hi', hi⟩)
      simpa [y, Set.piecewise, hi', bits] using (congrFun hab ⟨i, hir⟩).symm
    · simp [y, hi']

private def cylinder {S : Set κ} (p : Finset (S × Bool)) : Set (κ → Bool) :=
  ⋂ i ∈ p, (fun x : κ → Bool => x i.1) ⁻¹' {i.2}

private lemma forbidden_cover [Uncountable A] (S : Set κ) (Z : Set (κ → Bool))
    (hZ : IsClosed Z) (hz : ∀ x ∈ Z, ∀ y, EqOn x y S → y ∈ Z)
    (E : A → Set (κ → Bool)) (hE : ∀ a, IsClopen (E a))
    (hd : ∀ y ∈ Z, ∀ a b, y ∈ E a → y ∈ E b → a = b) :
    ∃ t : Finset (Finset (S × Bool) × A),
      (∀ x ∈ Z, ∃ p ∈ t, x ∈ cylinder p.1) ∧
      ∀ p ∈ t, ∀ x ∈ cylinder p.1, x ∉ E p.2 := by
  classical
  have localCover (x : Z) : ∃ p : Finset (S × Bool) × A, x.val ∈ cylinder p.1 ∧
      ∀ y ∈ cylinder p.1, y ∉ E p.2 := by
    obtain ⟨a, ha⟩ := missing_color S x E hE fun y hy => hd y (hz x x.property y hy)
    obtain ⟨s, hs⟩ := support (hE a)
    let q := (s.filter (· ∈ S)).attach.image fun i =>
      ((⟨i.val, (Finset.mem_filter.mp i.property).2⟩ : S), x.val i.val)
    refine ⟨(q, a), mem_iInter₂.mpr ?_, ?_⟩
    · intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
      rfl
    · intro y hy hey
      let z := S.piecewise x.val y
      apply ha z (by intro i hi; simp [z, hi])
      apply hs y hey
      intro i hi
      by_cases h : i ∈ S
      · have hp : (⟨i, h⟩, x.val i) ∈ q :=
          Finset.mem_image.mpr ⟨⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩, Finset.mem_attach _ _, rfl⟩
        have he : y i = x.val i := mem_iInter₂.mp hy _ hp
        simp [z, h, he]
      · simp [z, h]
  choose p hp hf using localCover
  have ho (x : Z) : IsOpen (cylinder (p x).1) :=
    isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply _)
  obtain ⟨t, ht⟩ := hZ.isCompact.elim_finite_subcover _ ho fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hp ⟨x, hx⟩⟩
  refine ⟨t.image p, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨p y, Finset.mem_image_of_mem p hy, hxy⟩
  · intro q hq
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hq
    exact hf y

private lemma finset_bound {X : Type} {c : Cardinal} (hc : ℵ₀ ≤ c) (h : #X ≤ c) :
    #(Finset X) ≤ c := by
  classical
  exact (mk_le_of_surjective List.toFinset_surjective).trans
    ((mk_list_le_max X).trans (max_le hc h))

private lemma prod_bound {X Y : Type} {c : Cardinal} (hc : ℵ₀ ≤ c) (h : #X ≤ c) (k : #Y ≤ c) :
    #(X × Y) ≤ c := by
  rw [mk_prod, lift_id, lift_id]
  exact mul_le_of_le hc h k

/-- **Colorings on a Cantor cube.** Suppose there are uncountably many colors and strictly
more positions than colors. Clopen tests for collisions of colors and clopen tests for a
position matching a color cannot realize every coloring without collisions if a position
matching two distinct colors forces those colors to collide. -/
public theorem no_cube_coloring [Uncountable A] (hAJ : #A < #J)
    (R : A → A → Set (κ → Bool)) (E : J → A → Set (κ → Bool))
    (hR : ∀ a b, IsClopen (R a b)) (hE : ∀ j a, IsClopen (E j a))
    (hd : ∀ x j a b, x ∈ E j a → x ∈ E j b → x ∈ R a b)
    (hr : ∀ c : J → A, ∃ x, (∀ a b, x ∈ R a b → a = b) ∧ ∀ j, x ∈ E j (c j)) : False := by
  classical
  have hA := aleph0_le_mk A
  have : Infinite J := infinite_iff.mpr (hA.trans hAJ.le)
  choose s hs using fun p : A × A => support (hR p.1 p.2)
  let S : Set κ := ⋃ p, (s p : Set κ)
  have hS : #S ≤ #A := (mk_iUnion_le _).trans
    (mul_le_of_le hA (prod_bound hA le_rfl le_rfl) (ciSup_le' fun _ => mk_le_aleph0.trans hA))
  let Z : Set (κ → Bool) := ⋂ a, ⋂ b, ⋂ (_ : a ≠ b), (R a b)ᶜ
  have hZ : IsClosed Z := isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_iInter fun _ => (hR a b).isOpen.isClosed_compl
  have hz (x) (hx : x ∈ Z) (y) (hxy : EqOn x y S) : y ∈ Z := by
    refine mem_iInter.mpr fun a => mem_iInter₂.mpr fun b hab hy => ?_
    exact mem_iInter₂.mp (mem_iInter.mp hx a) b hab
      (hs (a, b) y hy x (hxy.symm.mono fun _ hi => mem_iUnion.mpr ⟨(a, b), hi⟩))
  choose t ht hf using fun j => forbidden_cover S Z hZ hz (E j) (hE j)
    (fun x hx a b ha hb => by
      by_contra hab
      exact mem_iInter₂.mp (mem_iInter.mp hx a) b hab (hd x j a b ha hb))
  have hcodes : #(Finset (Finset (S × Bool) × A)) ≤ #A :=
    finset_bound hA (prod_bound hA (finset_bound hA
      (prod_bound hA hS (mk_le_aleph0.trans hA))) le_rfl)
  obtain ⟨u, hu⟩ := exists_infinite_fiber t (hcodes.trans_lt hAJ)
  obtain ⟨e⟩ := (le_def (↥u) (↥(t ⁻¹' {u}))).mp (mk_le_aleph0.trans (aleph0_le_mk _))
  let g (p : u) : J := (e p).val
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  let c := Function.extend g (fun p : u => p.val.2) (fun _ => Classical.arbitrary A)
  obtain ⟨x, hx, he⟩ := hr c
  have hxZ : x ∈ Z := mem_iInter.mpr fun a => mem_iInter₂.mpr fun b hab h => hab (hx a b h)
  obtain ⟨j⟩ := (inferInstance : Nonempty (↥(t ⁻¹' {u})))
  obtain ⟨p, hp, hxp⟩ := ht j x hxZ
  have hj : t j.val = u := j.property
  let q : u := ⟨p, hj ▸ hp⟩
  have hq : t (g q) = u := (e q).property
  apply hf (g q) p (hq.symm ▸ q.property) x hxp
  simpa only [c, hg.extend_apply, q] using he (g q)

end ClosedSubgroupNonDyadic

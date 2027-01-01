/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Conj

/-!
# Free bases for the normal closure of a word
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorPowerResiduallyFiniteKourovka8Problem68Wanted
namespace FiniteCovers

section Pivots

variable {G : Type} [Group G]

/-- A height function that separates some of a finite set of translates. -/
def HasHeights (G : Type) [Group G] : Prop :=
  ∀ S : Finset G, 1 < S.card → ∃ c d h : G → ℤ, (∀ s ∈ S, ∀ x, c (s * x) = d s + h x) ∧
    ∃ s ∈ S, ∃ u ∈ S, d s < d u

/-- Each translate `S*x` has a distinguished point `p x * x`. If that point belongs to
`S*y` for a different `y`, the translate indexed by `x` precedes the one indexed by `y`. -/
def Earlier (S : Finset G) (p : G → G) (x y : G) : Prop :=
  x ≠ y ∧ ∃ s ∈ S, p x * x = s * y

private theorem wf_layers {X : Type} (R L U : X → X → Prop) (h : X → ℤ)
    (l : WellFounded L) (u : WellFounded U)
    (dec : ∀ x y, R x y → (h x).natAbs < (h y).natAbs ∨
      (h x = h y ∧ if h y < 0 then L x y else U x y)) : WellFounded R := by
  have byHeight (n : ℕ) : ∀ y, (h y).natAbs = n → Acc R y := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hy
      have wf : WellFounded (fun x z ↦ if h y < 0 then L x z else U x z) := by
        by_cases hn : h y < 0
        · simpa [hn] using l
        · simpa [hn] using u
      suffices ∀ z, h z = h y → Acc R z from this y rfl
      intro z
      induction z using wf.induction with
      | h z hz =>
        intro he
        refine Acc.intro _ fun x hx ↦ ?_
        rcases dec x z hx with lt | ⟨eq, step⟩
        · exact ih _ (by rw [he, hy] at lt; exact lt) _ rfl
        · rw [he] at step
          exact hz x step (eq.trans he)
  exact ⟨fun x ↦ byHeight _ x rfl⟩

theorem pivots (hh : HasHeights G) (S : Finset G) (hs : S.Nonempty) :
    ∃ p : G → G, (∀ x, p x ∈ S) ∧ WellFounded (Earlier S p) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : S.card ≤ 1
    · obtain ⟨s, hs⟩ := hs
      refine ⟨fun _ ↦ s, fun _ ↦ hs, ⟨fun y ↦ Acc.intro _ ?_⟩⟩
      rintro x ⟨hne, a, ha, he⟩
      have eq := Finset.card_le_one.mp small a ha s hs
      subst a
      exact (hne (mul_left_cancel he)).elim
    obtain ⟨c, d, h, eq, s, hs', t, ht', hst⟩ := hh S (by omega)
    obtain ⟨a, ha, low⟩ := S.exists_min_image d hs
    obtain ⟨z, hz, high⟩ := S.exists_max_image d hs
    let L := S.filter fun i ↦ d i = d a
    let U := S.filter fun i ↦ d i = d z
    have l : L ⊂ S := by
      refine ⟨Finset.filter_subset _ _, fun e ↦ ?_⟩
      exact (not_le.mpr hst) ((Finset.mem_filter.mp (e ht')).2.le.trans (low s hs'))
    have u : U ⊂ S := by
      refine ⟨Finset.filter_subset _ _, fun e ↦ ?_⟩
      exact (not_le.mpr hst) ((high t ht').trans (Finset.mem_filter.mp (e hs')).2.ge)
    obtain ⟨p, hp, wp⟩ := ih L l ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
    obtain ⟨q, hq, wq⟩ := ih U u ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
    let f (x : G) := if h x < 0 then p x else q x
    have hf (x : G) : f x ∈ S := by
      unfold f
      split
      · exact l.1 (hp x)
      · exact u.1 (hq x)
    refine ⟨f, hf, wf_layers _ _ _ h wp wq ?_⟩
    rintro x y ⟨hne, i, hi, he⟩
    have e : d (f x) + h x = d i + h y := by rw [← eq _ (hf x), he, eq _ hi]
    by_cases neg : h x < 0
    · have ep : f x = p x := by simp [f, neg]
      rw [ep, (Finset.mem_filter.mp (hp x)).2] at e
      have := low i hi
      by_cases same : h x = h y
      · right
        refine ⟨same, ?_⟩
        rw [← same, ite_eq_left neg]
        exact ⟨hne, i, Finset.mem_filter.mpr ⟨hi, by omega⟩, ep ▸ he⟩
      · left; omega
    · have ep : f x = q x := by simp [f, neg]
      rw [ep, (Finset.mem_filter.mp (hq x)).2] at e
      have := high i hi
      by_cases same : h x = h y
      · right
        refine ⟨same, ?_⟩
        rw [← same, ite_eq_right neg]
        exact ⟨hne, i, Finset.mem_filter.mpr ⟨hi, by omega⟩, ep ▸ he⟩
      · left; omega

end Pivots

section Triangular

variable {I E A : Type} [Group A]

def pathProd (a : E → A) : List (E × Bool) → A
  | [] => 1
  | (i, b) :: l => (if b then a i else (a i)⁻¹) * pathProd a l

theorem pathProd_congr (a b : E → A) (l : List (E × Bool))
    (h : ∀ i ∈ l.map Prod.fst, a i = b i) : pathProd a l = pathProd b l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨i, k⟩
    simp only [List.map_cons, List.mem_cons] at h
    rw [pathProd, pathProd, h i (.inl rfl), ih fun j hj ↦ h j (.inr hj)]

theorem pathProd_append (a : E → A) (l m : List (E × Bool)) :
    pathProd a (l ++ m) = pathProd a l * pathProd a m := by
  induction l with
  | nil => simp [pathProd]
  | cons p l ih => cases p; simp [pathProd, ih, mul_assoc]

/-- If all edges in a signed path are distinct, prescribing its product in a group and the
labels of all but one edge of the path uniquely determines the remaining label. -/
theorem pathProd_solve (l : List (E × Bool)) (e : E)
    (hn : (l.map Prod.fst).Nodup) (he : e ∈ l.map Prod.fst) (a : E → A) (y : A) :
    ∃ z : A, ∀ b : E → A, (∀ i ∈ l.map Prod.fst, i ≠ e → b i = a i) →
      (pathProd b l = y ↔ b e = z) := by
  obtain ⟨⟨i, k⟩, hi, rfl⟩ := List.mem_map.mp he
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hi
  have hu : i ∉ u.map Prod.fst := by
    have hd := (List.nodup_append.mp (List.map_append ▸ hn :
      (u.map Prod.fst ++ ((i, k) :: v).map Prod.fst).Nodup)).2.2
    exact fun hm ↦ hd i hm i (by simp) rfl
  have hv : i ∉ v.map Prod.fst := by
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hn
    exact hn.2.1.1
  let z := (pathProd a u)⁻¹ * y * (pathProd a v)⁻¹
  refine ⟨if k then z else z⁻¹, ?_⟩
  change ∀ b : E → A, (∀ j ∈ _, j ≠ i → b j = a j) → (pathProd b _ = y ↔ b i = _)
  intro b h
  have eu := pathProd_congr b a u fun j hj ↦ h j (by simp [hj]) fun he ↦ hu (he ▸ hj)
  have ev := pathProd_congr b a v fun j hj ↦ h j (by simp [hj]) fun he ↦ hv (he ▸ hj)
  rw [pathProd_append, pathProd, eu, ev, eq_inv_mul_iff_mul_eq.symm, eq_mul_inv_iff_mul_eq.symm]
  cases k <;> simp [z, inv_eq_iff_eq_inv]

/-- A family of signed words with distinct pivots and a well-founded dependency relation. -/
structure Triangular (l : I → List (E × Bool)) (p : I → E) : Prop where
  simple : ∀ i, ((l i).map Prod.fst).Nodup
  occurs : ∀ i, p i ∈ (l i).map Prod.fst
  wf : WellFounded (fun i j ↦ i ≠ j ∧ p i ∈ (l j).map Prod.fst)

variable {l : I → List (E × Bool)} {p : I → E}

theorem Triangular.injective (t : Triangular l p) : Function.Injective p := by
  intro i j he
  by_contra h
  have h1 : i ≠ j ∧ p i ∈ (l j).map Prod.fst := ⟨h, he.symm ▸ t.occurs j⟩
  have h2 : j ≠ i ∧ p j ∈ (l i).map Prod.fst := ⟨Ne.symm h, he ▸ t.occurs i⟩
  exact t.wf.asymmetric i j h1 h2

theorem Triangular.unique (t : Triangular l p) (a b : E → A)
    (h : ∀ e ∉ Set.range p, a e = b e) (he : ∀ i, pathProd a (l i) = pathProd b (l i)) :
    a = b := by
  have hp (i : I) : a (p i) = b (p i) := by
    induction i using t.wf.induction with
    | h i ih =>
      obtain ⟨z, hz⟩ := pathProd_solve _ _ (t.simple i) (t.occurs i) b (pathProd b (l i))
      refine ((hz a ?_).mp (he i)).trans ((hz b (by simp)).mp rfl).symm
      intro e he ne
      by_cases ha : e ∈ Set.range p
      · obtain ⟨j, rfl⟩ := ha
        exact ih j ⟨fun e ↦ ne (congrArg p e), he⟩
      · exact h e ha
  funext e
  by_cases hm : e ∈ Set.range p
  · obtain ⟨i, rfl⟩ := hm
    exact hp i
  · exact h e hm

theorem Triangular.solve (t : Triangular l p) (a : E → A) (d : I → A) :
    ∃ b : E → A, (∀ e ∉ Set.range p, b e = a e) ∧ ∀ i, pathProd b (l i) = d i := by
  classical
  let R := fun i j ↦ i ≠ j ∧ p i ∈ (l j).map Prod.fst
  let localLabels (i : I) (f : ∀ j, R j i → A) (e : E) :=
    if h : ∃ j, R j i ∧ p j = e then f h.choose h.choose_spec.1 else a e
  let recVal (i : I) (f : ∀ j, R j i → A) :=
    (pathProd_solve _ _ (t.simple i) (t.occurs i) (localLabels i f) (d i)).choose
  let val := t.wf.fix recVal
  let b (e : E) := if h : e ∈ Set.range p then val h.choose else a e
  have be (i : I) : b (p i) = val i := by
    have h : p i ∈ Set.range p := ⟨i, rfl⟩
    simp [b, t.injective h.choose_spec]
  refine ⟨b, fun e he ↦ by simp only [b, he, ↓reduceDIte], fun i ↦ ?_⟩
  let f : ∀ j, R j i → A := fun j _ ↦ val j
  have ve : val i = recVal i f := WellFounded.fix_eq _ _ i
  refine ((pathProd_solve _ _ (t.simple i) (t.occurs i) (localLabels i f) (d i)).choose_spec
    b ?_).mpr ((be i).trans ve)
  intro e he ne
  by_cases hm : e ∈ Set.range p
  · obtain ⟨j, rfl⟩ := hm
    have h : ∃ k, R k i ∧ p k = p j := ⟨j, ⟨fun h ↦ ne (congrArg p h), he⟩, rfl⟩
    simp [be, localLabels, h, f, t.injective h.choose_spec.2]
  · have h : ¬ ∃ k, R k i ∧ p k = e := fun ⟨k, _, hk⟩ ↦ hm ⟨k, hk⟩
    simp only [b, localLabels, h, hm, ↓reduceDIte]

end Triangular

section Translates

variable {G : Type} [Group G] {X : Type}

/-- Edge path followed by a word, recording inverse traversals at the positive edge. -/
def traceEdges (ρ : FreeGroup X →* G) : List (X × Bool) → G → List ((X × G) × Bool)
  | [], _ => []
  | (i, true) :: l, x =>
    ((i, x), true) :: traceEdges ρ l ((ρ (FreeGroup.of i))⁻¹ * x)
  | (i, false) :: l, x =>
    ((i, ρ (FreeGroup.of i) * x), false) :: traceEdges ρ l (ρ (FreeGroup.of i) * x)

theorem traceEdges_length (ρ : FreeGroup X →* G) (w : List (X × Bool)) (x : G) :
    (traceEdges ρ w x).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons p l ih => rcases p with ⟨i, _ | _⟩ <;> simp [traceEdges, ih]

theorem traceEdges_translate (ρ : FreeGroup X →* G) (w : List (X × Bool)) (x y : G) :
    (traceEdges ρ w (x * y)).map Prod.fst =
      ((traceEdges ρ w x).map Prod.fst).map (fun p ↦ (p.1, p.2 * y)) := by
  induction w generalizing x with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨i, _ | _⟩ <;>
      simp only [traceEdges, List.map_cons, ← mul_assoc, ih]

theorem triangular_of_heights (ρ : FreeGroup X →* G) (w : List (X × Bool)) (hw : w ≠ [])
    (hh : HasHeights G) (hn : ((traceEdges ρ w 1).map Prod.fst).Nodup) :
    ∃ p, Triangular (traceEdges ρ w) p := by
  classical
  let l := (traceEdges ρ w 1).map Prod.fst
  have hne : l ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [l, traceEdges_length, hw] at this
  obtain ⟨⟨i, y⟩, hy⟩ := List.exists_mem_of_ne_nil l hne
  let S := (l.toFinset.filter (fun p ↦ p.1 = i)).image Prod.snd
  have mem (s : G) : s ∈ S ↔ (i, s) ∈ l := by simp [S]
  obtain ⟨p, hp, wf⟩ := pivots hh S ⟨y, (mem y).mpr hy⟩
  have tr (x : G) : (traceEdges ρ w x).map Prod.fst = l.map (fun a ↦ (a.1, a.2 * x)) := by
    simpa [l] using traceEdges_translate ρ w 1 x
  refine ⟨fun x ↦ (i, p x * x), ?_, ?_, ?_⟩
  · intro x
    rw [tr]
    apply List.Nodup.map _ hn
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simpa using h
  · intro x
    rw [tr]
    exact List.mem_map.mpr ⟨(i, p x), (mem _).mp (hp x), rfl⟩
  · refine Subrelation.wf ?_ wf
    rintro x z ⟨hne, h⟩
    rw [tr] at h
    obtain ⟨⟨j, s⟩, hs, he⟩ := List.mem_map.mp h
    obtain ⟨rfl, hx⟩ := Prod.mk.inj he
    exact ⟨hne, s, (mem s).mpr hs, hx.symm⟩

end Translates

end FiniteCovers
end MathlibExt.GroupTheory.OneRelatorPowerResiduallyFiniteKourovka8Problem68Wanted

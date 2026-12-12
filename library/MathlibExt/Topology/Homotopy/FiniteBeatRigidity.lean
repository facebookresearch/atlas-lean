/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Separation.AlexandrovDiscrete
import Mathlib.Topology.Homotopy.Path
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Filter.Finite

/-!
# Beat points and rigidity of minimal finite spaces

## References

* J. P. May,
  [*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
  §§5–6, Proposition 5.10, Definition 6.5, Theorem 6.8 and Corollary 6.9, pp. 9–12.
-/

public noncomputable section

open ContinuousMap Set Topology Filter
open scoped unitInterval

namespace Topology.FiniteCore

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Upbeat points in the finite-space order.**
A point is upbeat if its strict upper set has a least element. Here $x\leq y$ means that
every open neighborhood of $y$ contains $x$; this fixes the direction convention.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§6, Definition 6.5(a), p. 11, for finite spaces. The same condition is defined here without
finiteness. -/
@[expose] def UpBeat (x : X) : Prop :=
  ∃ y, (x ⤳ y ∧ ¬ y ⤳ x) ∧ ∀ z, x ⤳ z → ¬ z ⤳ x → y ⤳ z

/-- **Downbeat points in the finite-space order.**
A point is downbeat if its strict lower set has a greatest element, where $x\leq y$
means that every open neighborhood of $y$ contains $x$.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§6, Definition 6.5(b), p. 11, for finite spaces. The same condition is defined here without
finiteness. -/
@[expose] def DownBeat (x : X) : Prop :=
  ∃ y, (y ⤳ x ∧ ¬ x ⤳ y) ∧ ∀ z, z ⤳ x → ¬ x ⤳ z → z ⤳ y

/-- **Minimality of a finite space relative to marked points.**
A space is minimal relative to $A$ if it is $T_0$ and every upbeat or downbeat point
belongs to $A$. With no marks this excludes all beat points.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§6, Definition 6.5, p. 11, for the unmarked and one-point versions. Allowing a set of marks
is a generalization here. -/
structure MinimalRel (A : Set X) : Prop where
  t0 : T0Space X
  mem_of_beat : ∀ x, UpBeat x ∨ DownBeat x → x ∈ A

/-- **Comparable maps are homotopic relative to their coincidence set.**
Let $f,g:X\to Y$ be continuous maps, and suppose that for each $x$, every open
neighborhood of $g(x)$ contains $f(x)$. Then $f$
and $g$ are homotopic by a homotopy which stays fixed wherever the two maps agree.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§5, Proposition 5.10, pp. 9–10, for finite target. The arbitrary-target version is derived here. -/
theorem homotopicRel_of_specializes (f g : C(X, Y)) (h : ∀ x, f x ⤳ g x) :
    f.HomotopicRel g {x | f x = g x} := by
  classical
  let S : Set (I × X) := Prod.fst ⁻¹' {1}
  have hs : IsClosed S := isClosed_singleton.preimage continuous_fst
  let H : C(I × X, Y) := ⟨S.piecewise (g ∘ Prod.snd) (f ∘ Prod.snd),
    hs.continuous_piecewise_of_specializes (g.continuous.comp continuous_snd)
      (f.continuous.comp continuous_snd) (fun p => h p.2)⟩
  refine ⟨⟨H, ?_, ?_⟩, ?_⟩
  · intro x; simp [H, S, Set.piecewise]
  · intro x; simp [H, S, Set.piecewise]
  · intro t x hx; change f x = g x at hx; simp [H, S, Set.piecewise, hx]

private lemma exists_moved_lower {P : Type*} [PartialOrder P] [Finite P]
    (f : P → P) (hm : Monotone f) (hle : ∀ x, f x ≤ x) (hne : ∃ x, f x ≠ x) :
    ∃ x, f x ≠ x ∧ f x < x ∧ ∀ z, z < x → z ≤ f x := by
  let S := {x | f x ≠ x}
  obtain ⟨x, hx, hmin⟩ := (Set.toFinite S).exists_minimal hne
  refine ⟨x, hx, lt_of_le_of_ne (hle x) hx, fun z hz => ?_⟩
  have fix : f z = z := by by_contra h; exact hz.not_ge (hmin h hz.le)
  exact fix ▸ hm hz.le

private lemma fixed_of_comparable {A : Set X} [Finite X] (hA : MinimalRel A) (f : C(X, X))
    (fix : ∀ x ∈ A, f x = x) (h : (∀ x, x ⤳ f x) ∨ (∀ x, f x ⤳ x)) : f = .id X := by
  classical
  have := hA.t0
  let := specializationOrder X
  apply ContinuousMap.ext; intro a; by_contra ha
  have hm : Monotone f := f.continuous.specialization_monotone
  rcases h with h | h
  · obtain ⟨x, hx, lt, bound⟩ := exists_moved_lower (P := X) f hm h ⟨a, ha⟩
    exact hx (fix x (hA.mem_of_beat x (.inl ⟨f x, ⟨lt.le, lt.not_ge⟩,
      fun _ hz hn => bound _ (lt_of_le_not_ge hz hn)⟩)))
  · obtain ⟨x, hx, lt, bound⟩ := exists_moved_lower (P := Xᵒᵈ) f hm.dual h ⟨a, ha⟩
    exact hx (fix x (hA.mem_of_beat x (.inr ⟨f x, ⟨lt.le, lt.not_ge⟩,
      fun _ hz hn => bound _ (lt_of_le_not_ge hz hn)⟩)))

/-- **Rigidity of the identity on a minimal finite space.**
If a finite space is minimal relative to $A$, a self-map homotopic to the identity
relative to $A$ is the identity, not merely another map in its homotopy class.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§6, Theorem 6.8, p. 12, for unmarked and based finite spaces. The relative marked-set
formulation is derived here. -/
theorem MinimalRel.eq_id_of_homotopicRel [Finite X] {A : Set X} (hA : MinimalRel A)
    {f : C(X, X)} (hf : f.HomotopicRel (.id X) A) : f = .id X := by
  obtain ⟨H⟩ := hf
  let M : I → C(X, X) := H.toHomotopy.curry
  have near (s : I) : ∀ᶠ t in 𝓝 s, ∀ x, M t x ⤳ M s x := by
    apply eventually_all.mpr; intro x
    have hc : Continuous (fun t : I => M t x) := (H.toHomotopy.evalAt x).continuous
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (nhdsKer_singleton_subset_iff_mem_nhds.mp (Subset.rfl : nhdsKer {M s x} ⊆ _))] with t ht
    exact mem_nhdsKer_singleton.mp ht
  have fix (s : I) (x : X) (hx : x ∈ A) : M s x = x := H.eq_snd s hx
  let S : Set I := {s | M s = .id X}
  have hc : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp; rw [isOpen_iff_mem_nhds]; intro s hs
      filter_upwards [near s] with t ht
      intro he; apply hs
      exact fixed_of_comparable hA _ (fix s) (.inl fun x => by
        have e : M t x = x := DFunLike.congr_fun he x; simpa only [e] using ht x)
    · rw [isOpen_iff_mem_nhds]; intro s hs
      filter_upwards [near s] with t ht
      exact fixed_of_comparable hA _ (fix t) (.inr fun x => by
        have e : M s x = x := DFunLike.congr_fun hs x; simpa only [e] using ht x)
  have h1 : (1 : I) ∈ S := ContinuousMap.ext (H.apply_one)
  have h0 : (0 : I) ∈ S := hc.eq_univ ⟨1, h1⟩ ▸ Set.mem_univ _
  exact (ContinuousMap.ext H.apply_zero).symm.trans h0

/-- **Homotopy equivalences of minimal finite spaces are homeomorphisms.**
If two finite spaces have no beat points and are $T_0$, the forward map of any homotopy
equivalence is a homeomorphism, with its specified homotopy inverse as actual inverse.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§6, Corollary 6.9, p. 12. -/
def MinimalRel.homeomorphOfEquiv [Finite X] [Finite Y] (hX : MinimalRel (∅ : Set X))
    (hY : MinimalRel (∅ : Set Y)) (e : X ≃ₕ Y) : X ≃ₜ Y where
  toFun := e
  invFun := e.symm
  left_inv := DFunLike.congr_fun (hX.eq_id_of_homotopicRel (homotopicRel_empty.mpr e.left_inv))
  right_inv := DFunLike.congr_fun (hY.eq_id_of_homotopicRel (homotopicRel_empty.mpr e.right_inv))
  continuous_toFun := e.continuous
  continuous_invFun := e.symm.continuous

lemma MinimalRel.homeomorphOfEquiv_apply [Finite X] [Finite Y] (hX : MinimalRel (∅ : Set X))
    (hY : MinimalRel (∅ : Set Y)) (e : X ≃ₕ Y) (x : X) : hX.homeomorphOfEquiv hY e x = e x :=
  by rfl

end Topology.FiniteCore

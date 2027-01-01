/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.FiniteBeatRigidity
import Mathlib.Data.Set.Card

/-!
# Cores of finite spaces

## References

* J. P. May,
  [*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
  §6, Definition 6.5 and Theorems 6.7–6.8, pp. 11–12; Corollaries 6.9–6.10, p. 12.
-/

public noncomputable section

open ContinuousMap Set Topology Function
open scoped unitInterval

namespace Topology.FiniteCore

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A core containing a designated set of points.**
A subspace $S$ is a core relative to $M$ if it contains $M$, is minimal with those points
marked, and is a strong deformation retract of the ambient space. All of $S$, not just
$M$, stays fixed throughout the deformation.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§6, Definition 6.5, p. 11, for unmarked and based cores. The marked-set version is defined here. -/
structure IsCoreRel (M S : Set X) : Prop where
  contains : M ⊆ S
  minimal : MinimalRel (Subtype.val ⁻¹' M : Set S)
  deforms : ∃ r : C(X, S), (ContinuousMap.id X).HomotopicRel ((subtypeVal S).comp r) S

private abbrev Deforms (S : Set X) :=
  ∃ r : C(X, S), (ContinuousMap.id X).HomotopicRel ((subtypeVal S).comp r) S

-- Move just x to y. These two tests precisely keep the fold monotone at the changed point.
private lemma fold [AlexandrovDiscrete X] (x y : X) (hne : y ≠ x) (cmp : x ⤳ y ∨ y ⤳ x)
    (lo : ∀ z, z ≠ x → z ⤳ x → z ⤳ y) (hi : ∀ z, z ≠ x → x ⤳ z → y ⤳ z) :
    ∃ F : C(X, X), (∀ z, F z ≠ x) ∧ (ContinuousMap.id X).HomotopicRel F {x}ᶜ := by
  classical
  let f (z : X) := if z = x then y else z
  have mono (a b : X) (hab : a ⤳ b) : f a ⤳ f b := by
    by_cases ha : a = x <;> by_cases hb : b = x
    · simpa [f, ha, hb] using (specializes_refl y)
    · subst a; simpa [f, hb] using hi b hb hab
    · subst b; simpa [f, ha] using lo a ha hab
    · simpa [f, ha, hb] using hab
  let F : C(X, X) := ⟨f, continuous_def.mpr fun U hU => isOpen_iff_forall_specializes.mpr
    (fun a b hab hb => (mono a b hab).mem_open hU hb)⟩
  refine ⟨F, fun z => by by_cases hz : z = x <;> simp [F, f, hz, hne], ?_⟩
  have fixed (z : X) (hz : z ∈ ({x}ᶜ : Set X)) : F z = z := ite_eq_right hz
  rcases cmp with h | h
  · have hpt (z : X) : z ⤳ F z := by by_cases hz : z = x <;> simp [F, f, hz, h, specializes_refl]
    obtain ⟨H⟩ := homotopicRel_of_specializes (.id X) F hpt
    exact ⟨⟨H.toHomotopy, fun t z hz => H.eq_fst t (fixed z hz).symm⟩⟩
  · have hpt (z : X) : F z ⤳ z := by by_cases hz : z = x <;> simp [F, f, hz, h, specializes_refl]
    obtain ⟨H⟩ := homotopicRel_of_specializes F (.id X) hpt
    exact ⟨⟨H.symm.toHomotopy, fun t z hz => H.symm.eq_fst t (fixed z hz)⟩⟩

private lemma fold_beat [AlexandrovDiscrete X] [T0Space X] {x : X} (h : UpBeat x ∨ DownBeat x) :
    ∃ F : C(X, X), (∀ z, F z ≠ x) ∧ (ContinuousMap.id X).HomotopicRel F {x}ᶜ := by
  rcases h with ⟨y, ⟨xy, hy⟩, m⟩ | ⟨y, ⟨yx, hy⟩, m⟩
  · exact fold x y (fun e => hy (e ▸ specializes_refl x)) (.inl xy)
      (fun _ _ hzx => hzx.trans xy) (fun z hn hxz => m z hxz (fun hz => hn (hz.antisymm hxz).eq))
  · exact fold x y (fun e => hy (e ▸ specializes_refl x)) (.inr yx)
      (fun z hn hzx => m z hzx (fun hz => hn (hzx.antisymm hz).eq)) (fun _ _ hxz => yx.trans hxz)

/-- **Deleting one beat point is a strong deformation retraction.**
If $X$ is a $T_0$ space in which arbitrary intersections of open sets are open, deleting a
beat point $x$ gives a continuous retraction onto its complement. The identity deforms to
that retraction followed by inclusion, fixing every point other than $x$ at every time.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§6, proof of Theorem 6.7, p. 12, for finite spaces. The extension to Alexandrov spaces is
derived here. -/
theorem delete_beat [AlexandrovDiscrete X] [T0Space X] {x : X} (h : UpBeat x ∨ DownBeat x) :
    ∃ r : C(X, ({x}ᶜ : Set X)), (ContinuousMap.id X).HomotopicRel
      ((subtypeVal _).comp r) {x}ᶜ := by
  obtain ⟨F, hF, H⟩ := fold_beat h
  exact ⟨⟨fun z => ⟨F z, hF z⟩, F.continuous.subtype_mk _⟩, H⟩

-- A non-T₀ space has two distinct indistinguishable points. When the marks are T₀ at
-- most one of that pair can be marked, so one can delete an unmarked member of that pair
-- without losing a mark.
private lemma step [Finite X] (A : Set X)
    (sep : ∀ x ∈ A, ∀ y ∈ A, Inseparable x y → x = y) (h : ¬ MinimalRel A) :
    ∃ x ∉ A, ∃ F : C(X, X), (∀ z, F z ≠ x) ∧ (ContinuousMap.id X).HomotopicRel F {x}ᶜ := by
  classical
  by_cases ht : T0Space X
  · have hb : ¬ ∀ x, UpBeat x ∨ DownBeat x → x ∈ A := fun hall => h ⟨ht, hall⟩
    push Not at hb
    obtain ⟨x, beat, hx⟩ := hb
    exact ⟨x, hx, fold_beat beat⟩
  · rw [t0Space_iff_inseparable] at ht; push Not at ht
    obtain ⟨x, y, he, hne⟩ := ht
    have del (a b : X) (hab : Inseparable a b) (hn : a ≠ b) (ha : a ∉ A) :=
      And.intro ha (fold a b hn.symm (.inl hab.specializes)
        (fun _ _ hz => hz.trans hab.specializes) (fun _ _ hz => hab.specializes'.trans hz))
    by_cases hx : x ∈ A
    · exact ⟨y, del y x he.symm hne.symm (fun hy => hne (sep x hx y hy he))⟩
    · exact ⟨x, del x y he hne hx⟩

private lemma remove_from_retract {S : Set X} (hd : Deforms S) (x : S) (F : C(S, S))
    (hf : ∀ z, F z ≠ x) (hF : (ContinuousMap.id S).HomotopicRel F {x}ᶜ) :
    Deforms (S \ {x.val}) := by
  obtain ⟨r, ⟨H⟩⟩ := hd; obtain ⟨K⟩ := hF
  let T := S \ {x.val}
  let R : C(X, T) := ⟨fun z => ⟨(F (r z)).val, (F (r z)).property, fun e => hf _ (Subtype.ext e)⟩,
    (continuous_subtype_val.comp (F.continuous.comp r.continuous)).subtype_mk _⟩
  have L : (ContinuousMap.id X).HomotopyRel ((subtypeVal S).comp r) T :=
    ⟨H.toHomotopy, fun t z hz => H.eq_fst t hz.1⟩
  have J : ((subtypeVal S).comp r).HomotopyRel ((subtypeVal T).comp R) T := by
    refine ⟨(Homotopy.refl (subtypeVal S)).comp (K.toHomotopy.compContinuousMap r), ?_⟩
    intro t z hz
    have hr : z = (r z).val := H.fst_eq_snd hz.1
    have hn : r z ≠ x := fun e => hz.2 (hr.trans (congrArg Subtype.val e))
    exact congrArg Subtype.val (K.eq_fst t hn)
  exact ⟨R, ⟨L.trans J⟩⟩

/-- **Existence of a finite-space core relative to distinguishable marked points.**
In a finite space, a marked subspace $M$ is contained in a core relative to $M$ exactly
when $M$ is $T_0$ in its subspace topology. In particular a core exists with no marks or
with any single prescribed point, including when the ambient space is not $T_0$.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§6, Theorem 6.7 and its proof, p. 12, for the unmarked and based existence statements.
The condition for an arbitrary fixed set is derived here. -/
theorem exists_coreRel_iff [Finite X] (M : Set X) : (∃ S, IsCoreRel M S) ↔ T0Space M := by
  classical
  constructor
  · rintro ⟨S, h⟩; have := h.minimal.t0
    exact t0Space_of_injective_of_continuous (Set.inclusion_injective h.contains)
      (continuous_inclusion h.contains)
  · intro hM
    let Good (k : ℕ) := ∃ S : Set X, M ⊆ S ∧ Deforms S ∧ Nat.card S = k
    have ex : ∃ k, Good k := by
      refine ⟨_, univ, subset_univ _, ⟨⟨fun z => ⟨z, trivial⟩, continuous_id.subtype_mk _⟩,
        HomotopicRel.refl (.id X)⟩, rfl⟩
    obtain ⟨S, hMS, hs, hn⟩ := Nat.find_spec ex
    refine ⟨S, hMS, ?_, hs⟩
    by_contra hmin
    have sep (a : S) (ha : a.val ∈ M) (b : S) (hb : b.val ∈ M) (h : Inseparable a b) : a = b := by
      have e : Inseparable (⟨a.val, ha⟩ : M) ⟨b.val, hb⟩ :=
        IsInducing.subtypeVal.inseparable_iff.mp (h.map continuous_subtype_val)
      exact Subtype.ext (congrArg (fun z : M => z.val) e.eq)
    obtain ⟨x, hx, F, hf, hF⟩ := step (Subtype.val ⁻¹' M : Set S) sep hmin
    let T := S \ {x.val}
    have hMT : M ⊆ T := fun z hz =>
      ⟨hMS hz, fun e => hx (show x.val ∈ M from (show z = x.val from e) ▸ hz)⟩
    have sub : T ⊂ S := ⟨sdiff_subset, fun h => (h x.property).2 rfl⟩
    have smaller : Nat.card T < Nat.card S := Set.ncard_lt_ncard sub
    exact (Nat.find_min' ex (show Good (Nat.card T) from
      ⟨T, hMT, remove_from_retract hs x F hf hF, rfl⟩)).not_gt (hn ▸ smaller)

/-- **Every finite space admits a core, also with a prescribed basepoint.**
For a finite space and a set of at most one marked point, a strong deformation retract
exists which contains the mark, is $T_0$, and has no beat points outside the marked set.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§6, Theorem 6.7, p. 12. -/
theorem exists_core [Finite X] (M : Set X) (hM : M.Subsingleton) : ∃ S, IsCoreRel M S := by
  have := hM.coe_sort
  exact (exists_coreRel_iff M).mpr inferInstance

/-- **A core carries the homotopy type of the original space by inclusion.**
The inclusion of a core into its ambient space is the forward map of a homotopy equivalence.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§6, Definition 6.5 and Corollary 6.10, pp. 11–12, for finite cores. The statement uses the
actual inclusion and does not require finiteness once the core is given. -/
def IsCoreRel.inclusionEquiv {M S : Set X} (h : IsCoreRel M S) : S ≃ₕ X := by
  let r := h.deforms.choose
  have H := h.deforms.choose_spec
  exact ⟨subtypeVal S, r, by
    have eq : r.comp (subtypeVal S) = .id S := ContinuousMap.ext fun z =>
      Subtype.ext (H.fst_eq_snd z.property).symm
    rw [eq], H.homotopic.symm⟩

lemma IsCoreRel.inclusionEquiv_apply {M S : Set X} (h : IsCoreRel M S) (s : S) :
    h.inclusionEquiv s = s.val := by rfl

-- Going from S to T and back is homotopic to the identity on S relative to the marks:
-- project the reversed T-deformation to S, after restricting its source to S.
private lemma core_roundtrip [Finite X] {M S T : Set X} (hS : IsCoreRel M S) (hMT : M ⊆ T)
    (r : C(X, S)) (s : C(X, T)) (hr : (ContinuousMap.id X).HomotopicRel ((subtypeVal S).comp r) S)
    (hs : (ContinuousMap.id X).HomotopicRel ((subtypeVal T).comp s) T) :
    (r.comp (subtypeVal T)).comp (s.comp (subtypeVal S)) = .id S := by
  obtain ⟨H⟩ := hs
  have end_eq : r.comp (subtypeVal S) = .id S := ContinuousMap.ext fun z =>
    Subtype.ext (hr.fst_eq_snd z.property).symm
  apply hS.minimal.eq_id_of_homotopicRel
  rw [← end_eq]
  refine ⟨⟨(Homotopy.refl r).comp (H.symm.toHomotopy.compContinuousMap (subtypeVal S)), ?_⟩⟩
  intro t z hz; exact congrArg r (H.symm.eq_fst t (hMT hz))

/-- **Two cores in the same finite space are homeomorphic fixing the marks.**
If $S$ and $T$ are cores relative to the same set $M$ in a finite space, there is a
homeomorphism $S\to T$ which acts as the identity on $M$. It need not be the identity on
all of $S$, nor are the two subspaces asserted to be equal.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§6, Corollary 6.10, p. 12, for uniqueness up to homeomorphism. The simultaneous
pointwise preservation of a set of marks is derived here. -/
theorem IsCoreRel.homeomorph_fixing [Finite X] {M S T : Set X} (hS : IsCoreRel M S)
    (hT : IsCoreRel M T) : ∃ e : S ≃ₜ T, ∀ z : S, z.val ∈ M → (e z).val = z.val := by
  obtain ⟨r, hr⟩ := hS.deforms
  obtain ⟨s, hs⟩ := hT.deforms
  let f := s.comp (subtypeVal S)
  let g := r.comp (subtypeVal T)
  have left : g.comp f = .id S := core_roundtrip hS hT.contains r s hr hs
  have right : f.comp g = .id T := core_roundtrip hT hS.contains s r hs hr
  exact ⟨⟨⟨f, g, DFunLike.congr_fun left, DFunLike.congr_fun right⟩, f.continuous, g.continuous⟩,
    fun _ hz => (hs.fst_eq_snd (hT.contains hz)).symm⟩

/-- **Finite spaces have the same homotopy type exactly when their cores are homeomorphic.**
Given cores $S$ and $T$ of two finite spaces $X$ and $Y$ with no marked points,
$X$ and $Y$ are homotopy equivalent exactly when $S$ and $T$ are homeomorphic. In
particular any two such cores of the same finite space are homeomorphic.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§6, Corollary 6.10, p. 12. -/
theorem homotopyEquiv_iff_core_homeomorph [Finite X] [Finite Y] {S : Set X} {T : Set Y}
    (hS : IsCoreRel ∅ S) (hT : IsCoreRel ∅ T) : Nonempty (X ≃ₕ Y) ↔ Nonempty (S ≃ₜ T) := by
  have hs : MinimalRel (∅ : Set S) := hS.minimal
  have ht : MinimalRel (∅ : Set T) := hT.minimal
  constructor
  · rintro ⟨e⟩; exact ⟨hs.homeomorphOfEquiv ht
      ((hS.inclusionEquiv.trans e).trans hT.inclusionEquiv.symm)⟩
  · rintro ⟨e⟩; exact ⟨(hS.inclusionEquiv.symm.trans e.toHomotopyEquiv).trans hT.inclusionEquiv⟩

end Topology.FiniteCore

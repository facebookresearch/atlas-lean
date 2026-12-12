/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import MathlibExt.Topology.Covering.Lemmas
public import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial

/-!
# Covering maps and higher homotopy groups

A covering map `p : E → X` induces bijections `HomotopyGroup N E e → HomotopyGroup N X (p e)`
whenever the index type `N` of the cube has at least two elements, so isomorphisms
`π_ n E e ≃* π_ n X (p e)` for every `n ≥ 2` (Hatcher, Proposition 4.1). As a consequence, the
circle and the tori `Fin n → Circle`, whose covering spaces `ℝ` and `Fin n → ℝ` have trivial
homotopy groups, have trivial homotopy groups in every degree at least `2`.

* `IsCoveringMap.mapOfEq_bijective`: the map induced on `HomotopyGroup N` by a covering map is
  bijective when `N` is nontrivial.
* `IsCoveringMap.mapOfEqMonoidHom_pi_bijective`: the homomorphism induced on `π_ (n + 2)` by a
  covering map is bijective.
* `Circle.subsingleton_homotopyGroup_pi` and `Circle.subsingleton_homotopyGroup_pi_torus`: the
  homotopy groups `π_ n` of the circle for `n ≥ 2`, and of a torus for `n > 1`, are trivial.

Surjectivity lifts a generalized loop, read as a homotopy of maps of a cube of dimension one less,
through the covering map; injectivity lifts a homotopy relative to the boundary of the cube, using
that the cube is connected and that its boundary is nonempty.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1,
  Proposition 4.1 and the paragraph after it (pages 342–343).
-/

@[expose] public section

open scoped Topology Topology.Homotopy unitInterval

noncomputable section

variable {N E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

namespace IsCoveringMap

/-- A point of the boundary of `I^N` has `i`th coordinate `0` or `1`, or its other coordinates
lie on the boundary of the cube indexed by `{j // j ≠ i}`. -/
private theorem splitAt_mem_boundary [DecidableEq N] {y : I^N} (hy : y ∈ Cube.boundary N)
    (i : N) : ((Cube.splitAt i y).1 = 0 ∨ (Cube.splitAt i y).1 = 1) ∨
      (Cube.splitAt i y).2 ∈ Cube.boundary { j // j ≠ i } := by
  obtain ⟨k, hk⟩ := hy
  by_cases hki : k = i
  · subst hki
    exact Or.inl hk
  · exact Or.inr ⟨⟨k, hki⟩, hk⟩

variable {p : C(E, X)}

/-- Every generalized loop at `p e` lifts through a covering map `p` to a generalized loop at `e`,
when the index type `N` of the cube is nontrivial. -/
private theorem exists_genLoop_lift (hp : IsCoveringMap p) [Nontrivial N] (e : E)
    (f : Ω^ N X (p e)) : ∃ g : Ω^ N E e, GenLoop.mapOfEq p rfl g = f := by
  classical
  obtain ⟨i⟩ : Nonempty N := inferInstance
  obtain ⟨j, hj⟩ := exists_ne i
  let H : C(I × I^{ k // k ≠ i }, X) :=
    (f : C(I^N, X)).comp (Cube.insertAt i : C(I × I^{ k // k ≠ i }, I^N))
  have hH : ∀ t a, ((t = 0 ∨ t = 1) ∨ a ∈ Cube.boundary { k // k ≠ i }) → H (t, a) = p e :=
    fun t a h ↦ GenLoop.boundary f _ (Cube.insertAt_boundary i h)
  have H_0 : ∀ a, H (0, a) = p (ContinuousMap.const _ e a) :=
    fun a ↦ hH 0 a (Or.inl (Or.inl rfl))
  set L := hp.liftHomotopy H (ContinuousMap.const _ e) H_0
  have hL : ∀ ta, p (L ta) = H ta := fun ta ↦ congr_fun (hp.liftHomotopy_lifts H _ H_0) ta
  have hL0 : ∀ a, L (0, a) = e := fun a ↦ hp.liftHomotopy_zero H _ H_0 a
  -- Over the boundary of the smaller cube, the lifted paths stay at `e`.
  have hLb : ∀ t, ∀ a ∈ Cube.boundary { k // k ≠ i }, L (t, a) = e := by
    intro t a ha
    rw [← hL0 a]
    exact hp.const_of_comp (g := fun s : I ↦ L (s, a)) (by fun_prop)
      (fun s s' ↦ by rw [hL, hL, hH _ _ (Or.inr ha), hH _ _ (Or.inr ha)]) t 0
  -- At time `1` the lift is constant, since the smaller cube is connected.
  have hL1 : ∀ a, L (1, a) = e := by
    intro a
    have hbd : (fun _ ↦ 0 : I^{ k // k ≠ i }) ∈ Cube.boundary { k // k ≠ i } :=
      ⟨⟨j, hj⟩, Or.inl rfl⟩
    rw [← hLb 1 _ hbd]
    exact hp.const_of_comp (g := fun b : I^{ k // k ≠ i } ↦ L (1, b)) (by fun_prop)
      (fun b b' ↦ by rw [hL, hL, hH _ _ (Or.inl (Or.inr rfl)), hH _ _ (Or.inl (Or.inr rfl))]) a _
  refine ⟨⟨L.comp (Cube.splitAt i : C(I^N, I × I^{ k // k ≠ i })), fun y hy ↦ ?_⟩, ?_⟩
  · have key := splitAt_mem_boundary hy i
    change L (Cube.splitAt i y) = e
    generalize Cube.splitAt i y = ta at key ⊢
    obtain ⟨t, a⟩ := ta
    rcases key with (h | h) | h
    · rw [show t = 0 from h, hL0]
    · rw [show t = 1 from h, hL1]
    · exact hLb t a h
  · ext y
    change p (L (Cube.splitAt i y)) = f y
    rw [hL]
    change f ((Cube.insertAt i) (Cube.splitAt i y)) = f y
    rw [Homeomorph.symm_apply_apply]

/-- **A covering map induces bijections on homotopy groups of cubes of dimension at least two.**
Let $p\colon E \to X$ be a covering map, $e \in E$, and let $N$ be a set with at least two
elements. Then the map $p_*\colon \pi_N(E, e) \to \pi_N(X, p(e))$, $[f] \mapsto [p \circ f]$, is
bijective, where $\pi_N(Y, y)$ is the set of homotopy classes, relative to the boundary of the
cube $[0,1]^N$, of continuous maps $[0,1]^N \to Y$ sending that boundary to $y$.

Source: A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 4.1,
page 342, which is the case $N = \{1, \dots, n\}$ with $n \ge 2$. -/
theorem mapOfEq_bijective (hp : IsCoveringMap p) [Nontrivial N] (e : E) :
    Function.Bijective (HomotopyGroup.mapOfEq (N := N) p (rfl : p e = p e)) := by
  refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
  · induction a using Quotient.inductionOn with | h g₀ => ?_
    induction b using Quotient.inductionOn with | h g₁ => ?_
    rw [HomotopyGroup.mapOfEq_mk, HomotopyGroup.mapOfEq_mk] at hab
    have h' : GenLoop.Homotopic (GenLoop.mapOfEq p rfl g₀) (GenLoop.mapOfEq p rfl g₁) :=
      Quotient.exact hab
    obtain ⟨i⟩ : Nonempty N := inferInstance
    have hb : (fun _ ↦ 0 : I^N) ∈ Cube.boundary N := ⟨i, Or.inl rfl⟩
    exact Quotient.sound ((hp.homotopicRel_iff_comp
      ⟨_, hb, (GenLoop.boundary g₀ _ hb).trans (GenLoop.boundary g₁ _ hb).symm⟩).mpr h')
  · induction b using Quotient.inductionOn with | h f => ?_
    obtain ⟨g, hg⟩ := hp.exists_genLoop_lift e f
    exact ⟨⟦g⟧, by rw [HomotopyGroup.mapOfEq_mk, hg]⟩

/-- **A covering map induces isomorphisms on $\pi_n$ for $n \ge 2$.** Let $p\colon E \to X$ be a
covering map and $e \in E$. For every $n \ge 0$, the group homomorphism
$p_*\colon \pi_{n+2}(E, e) \to \pi_{n+2}(X, p(e))$, $[f] \mapsto [p \circ f]$, is bijective, so it
is a group isomorphism. Thus $p_*$ is an isomorphism on $\pi_k$ for every $k \ge 2$.

Source: A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 4.1,
page 342. -/
theorem mapOfEqMonoidHom_pi_bijective (hp : IsCoveringMap p) (n : ℕ) (e : E) :
    Function.Bijective
      (HomotopyGroup.mapOfEqMonoidHom (N := Fin (n + 2)) p (rfl : p e = p e)) :=
  hp.mapOfEq_bijective e

/-- A covering map from a space all of whose homotopy groups indexed by `N` are trivial forces
those of the base, at the image points, to be trivial. -/
private theorem subsingleton_homotopyGroup (hp : IsCoveringMap p) [Nontrivial N] (e : E)
    [Subsingleton (HomotopyGroup N E e)] : Subsingleton (HomotopyGroup N X (p e)) := by
  have hs := (hp.mapOfEq_bijective (N := N) e).surjective
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hs a
  obtain ⟨b, rfl⟩ := hs b
  rw [Subsingleton.elim a b]

end IsCoveringMap

namespace Circle

/-- **The higher homotopy groups of the circle are trivial.** For every $n \ge 2$ and every point
$z$ of the unit circle $S^1 \subseteq \mathbb{C}$, the homotopy group $\pi_n(S^1, z)$ is
trivial.

Source: A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1, page
342, the paragraph after Proposition 4.1 (the circle has the contractible universal cover
$\mathbb{R}$). -/
theorem subsingleton_homotopyGroup_pi (n : ℕ) (hn : 2 ≤ n) (z : Circle) :
    Subsingleton (HomotopyGroup.Pi n Circle z) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨t, rfl⟩ := exp_surjective z
  have : Subsingleton (HomotopyGroup (Fin n) ℝ t) := subsingleton_homotopyGroup_of_module (a := t)
  exact isCoveringMap_exp.subsingleton_homotopyGroup (p := exp) t

/-- **The higher homotopy groups of a torus are trivial.** Let $T^m = S^1 \times \dots \times S^1$
be the product of $m$ copies of the unit circle $S^1 \subseteq \mathbb{C}$. For every $i > 1$ and
every point $z \in T^m$, the homotopy group $\pi_i(T^m, z)$ is trivial.

Source: A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1, pages
342–343, the paragraph after Proposition 4.1 (the torus has the universal cover
$\mathbb{R}^m$). -/
theorem subsingleton_homotopyGroup_pi_torus (m i : ℕ) (hi : 1 < i) (z : Fin m → Circle) :
    Subsingleton (HomotopyGroup.Pi i (Fin m → Circle) z) := by
  have : Nontrivial (Fin i) := Fin.nontrivial_iff_two_le.mpr hi
  let P : C(Fin m → ℝ, Fin m → Circle) :=
    ⟨Pi.map fun _ ↦ exp, continuous_pi fun k ↦ exp.continuous.comp (continuous_apply k)⟩
  have hP : IsCoveringMap P := IsCoveringMap.piMap fun _ ↦ isCoveringMap_exp
  choose t ht using fun k ↦ exp_surjective (z k)
  have hz : P t = z := funext ht
  have : Subsingleton (HomotopyGroup (Fin i) (Fin m → ℝ) t) :=
    subsingleton_homotopyGroup_of_module (a := t)
  rw [← hz]
  exact hP.subsingleton_homotopyGroup t

end Circle

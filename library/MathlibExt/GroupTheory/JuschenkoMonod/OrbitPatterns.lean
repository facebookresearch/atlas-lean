/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.ShiftSystem

/-! # Repetition of finite displacement patterns

On a fixed orbit in the Thue–Morse subshift, the displacement table of finitely many
full-group elements on a finite set of integer coordinates repeats with bounded gaps.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set

/-- On a free orbit, the displacement of the restricted permutation at time `j` is exactly
the integer exponent of the full-group element at the corresponding orbit point. -/
theorem orbitHom_cocycle {X : Type*} [TopologicalSpace X] [CompactSpace X] (T : X ≃ₜ X)
    (p : X) (free : Function.Injective (orbitPoint T p)) (g : fullGroup T) (c : X → ℤ)
    (hc : ∀ x, g.val x = (T ^ c x) x) (j : ℤ) :
    (orbitHom T p free g).val j = c (orbitPoint T p j) + j := by
  apply free
  rw [orbitHom_spec, hc]
  change _ = (T ^ (c (orbitPoint T p j) + j)) p
  rw [zpow_add, Homeomorph.mul_apply]
  rfl

/-- For any finite family of topological full-group elements on the Thue–Morse subshift
and any finite window of integer times, copies of their joint displacement pattern along
the orbit of `p` occur in every interval of some fixed length.

Source: [K. Juschenko and N. Monod, *Cantor systems, piecewise translations and simple
amenable groups* (Lemma 4.2, p. 786)][juschenko-monod2013cantor]. -/
theorem orbitHom_repeats (p : thueMorseSubshift.carrier)
    (K : Finset (fullGroup (restrictedShift thueMorseSubshift 1))) (J : Finset ℤ) :
    let π := orbitHom _ p (thueMorseOrbit_injective p)
    ∃ M : ℕ, ∀ n : ℤ, ∃ s : ℤ, n ≤ s ∧ s ≤ n + M ∧
      ∀ g ∈ K, ∀ j ∈ J, (π g).val (s + j) = s + (π g).val j := by
  let T := restrictedShift thueMorseSubshift 1
  choose c hcont hact using fun g : fullGroup T => g.property
  let U := ⋂ g ∈ K, ⋂ j ∈ J, (fun y => c g ((T ^ j) y)) ⁻¹' {c g ((T ^ j) p)}
  have hopen : IsOpen U := K.finite_toSet.isOpen_biInter fun g _ =>
    J.finite_toSet.isOpen_biInter fun j _ => (isOpen_discrete _).preimage
      ((hcont g).comp (T ^ j).continuous)
  have hp : p ∈ U := by simp [U]
  obtain ⟨M, hM⟩ := thueMorseSubshift_syndetic hopen ⟨p, hp⟩
  refine ⟨M, fun n => ?_⟩
  obtain ⟨r, hr, hur⟩ := hM p n
  refine ⟨n + r, by omega, by omega, fun g hg j hj => ?_⟩
  let s := n + (r : ℤ)
  have hshift : orbitPoint T p s ∈ U := by
    simp only [orbitPoint, T, restrictedShift_zpow]
    exact hur
  have hc : c g ((T ^ j) (orbitPoint T p s)) = c g ((T ^ j) p) :=
    mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hshift g) hg) j) hj
  have hjoint : orbitPoint T p (s + j) = (T ^ j) (orbitPoint T p s) := by
    rw [orbitPoint, add_comm, zpow_add, Homeomorph.mul_apply]
    rfl
  change (orbitHom T p _ g).val (s + j) = s + (orbitHom T p _ g).val j
  rw [orbitHom_cocycle T p _ g _ (hact g), orbitHom_cocycle T p _ g _ (hact g), hjoint, hc]
  change _ = s + (c g ((T ^ j) p) + j)
  omega

end MathlibExt.GroupTheory.JuschenkoMonod

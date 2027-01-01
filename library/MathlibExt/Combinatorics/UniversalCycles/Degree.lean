/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Vertex degrees of closed tight walks

Count the starting positions whose windows contain a specified letter. Each occurrence of the
letter gives one such position for each window offset. The calculation needs only that each
offset permutes the positions, and that there are no repeated letters within one window.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/- **Incidences of a letter in windows.** Let $I$ and $J$ be finite sets of positions and
offsets, $w$ a word on $I$, and $\sigma_j$ a permutation of $I$ for each $j\in J$.
Suppose that, for each $i\in I$, the letters $w(\sigma_j(i))$ are distinct as $j$ varies.
For each letter $x$, the number of positions whose window contains $x$ is $|J|$ times
the number of occurrences of $x$ in $w$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(vertex-degree divisibility for a closed walk)][glockJoosKuhnOsthus2020]. -/
private theorem card_incident_starts {I J α : Type*} [Fintype I] [Fintype J] [DecidableEq α]
    (w : I → α) (σ : J → Equiv.Perm I) (hd : ∀ i, Function.Injective fun j ↦ w (σ j i))
    (x : α) : Fintype.card {i : I // ∃ j, w (σ j i) = x} =
      Fintype.card J * Fintype.card {i : I // w i = x} := by
  classical
  let hit (i : {t : I // ∃ j, w (σ j t) = x}) : J := i.property.choose
  have hhit (i : {t : I // ∃ j, w (σ j t) = x}) : w (σ (hit i) i) = x := i.property.choose_spec
  rw [← Fintype.card_prod]
  apply Fintype.card_congr
  refine {
    toFun := fun i ↦ (hit i, ⟨σ (hit i) i, hhit i⟩)
    invFun := fun y ↦ ⟨(σ y.1).symm y.2, y.1, by simpa using y.2.property⟩
    left_inv := fun i ↦ Subtype.ext <| (σ (hit i)).symm_apply_apply _
    right_inv := ?_ }
  rintro ⟨j, t⟩
  let i : {s : I // ∃ l, w (σ l s) = x} := ⟨(σ j).symm t, j, by simpa using t.property⟩
  have hj : hit i = j := hd i <| (hhit i).trans (by simpa [i] using t.property.symm)
  apply Prod.ext
  · exact hj
  · exact Subtype.ext <| (congrArg (fun l ↦ σ l i) hj).trans ((σ j).apply_symm_apply _)

/-- **Divisibility after removing a closed tight walk.** Suppose $k>0$, $p>0$, and $w$ is a
cyclic word of length $p$ on $n$ letters. Each length-$k$ window consists of distinct letters,
and different starting positions give different sets of letters. If $k\mid\binom{n-1}{k-1}$
and $p\equiv\binom nk\pmod{2k}$, then the family of $k$-subsets not used by $w$ has size
divisible by $2k$, and the number of its members containing any fixed vertex is divisible by $k$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: removal of the spanning
walk)][glockJoosKuhnOsthus2020]. -/
public theorem residual_divisibility {n k p : ℕ} [NeZero p] (hk : 0 < k) (w : Fin p → Fin n)
    (hd : ∀ i, Function.Injective fun j : Fin k ↦ w (i + Fin.ofNat p j.val))
    (he : Function.Injective fun i : Fin p ↦ Finset.univ.image fun j : Fin k ↦
      w (i + Fin.ofNat p j.val))
    (hv : k ∣ (n - 1).choose (k - 1)) (hm : p ≡ n.choose k [MOD 2 * k]) :
    let E := Finset.univ.image fun i : Fin p ↦ Finset.univ.image fun j : Fin k ↦
      w (i + Fin.ofNat p j.val)
    let R := (Finset.univ : Finset (Fin n)).powersetCard k \ E
    2 * k ∣ R.card ∧ ∀ x : Fin n, k ∣ (R.filter (x ∈ ·)).card := by
  classical
  let W (i : Fin p) := Finset.univ.image fun j : Fin k ↦ w (i + Fin.ofNat p j.val)
  let E := Finset.univ.image W
  let K := (Finset.univ : Finset (Fin n)).powersetCard k
  change 2 * k ∣ (K \ E).card ∧ ∀ x : Fin n, k ∣ ((K \ E).filter (x ∈ ·)).card
  have hE : E ⊆ K := by
    intro S hS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    dsimp only [W]
    rw [Finset.card_image_of_injective _ (hd i), Finset.card_univ, Fintype.card_fin]
  constructor
  · have hsize : E.card = p := by
      dsimp only [E]
      rw [Finset.card_image_of_injective _ (show Function.Injective W from he)]
      simp
    simpa [Finset.card_sdiff_of_subset hE, hsize, K] using hm.dvd'
  · intro x
    let inc := fun S : Finset (Fin n) ↦ x ∈ S
    have hrem : ((K \ E).filter inc) = K.filter inc \ E.filter inc := by
      ext S
      simp [and_assoc]
      tauto
    rw [hrem, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hE)]
    apply Nat.dvd_sub
    · have hK := Finset.card_filter_powersetCard_subset ({x} : Finset (Fin n)) Finset.univ k
        (Finset.subset_univ _) (by rw [Finset.card_singleton]; omega)
      have hcount : (K.filter inc).card = (n - 1).choose (k - 1) := by simpa [K, inc] using hK
      exact hcount.symm ▸ hv
    · let σ (j : Fin k) := Equiv.addRight (Fin.ofNat p j.val)
      have hcount := card_incident_starts w σ hd x
      rw [Fintype.card_subtype] at hcount
      rw [show E.filter inc = (Finset.univ.filter fun i ↦ inc (W i)).image W from
        Finset.filter_image, Finset.card_image_of_injective _ he]
      refine ⟨Fintype.card {i : Fin p // w i = x}, ?_⟩
      rw [Fintype.card_fin] at hcount
      refine Eq.trans ?_ hcount
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro i _
      simp [inc, W, σ]

end MathlibExt.Combinatorics.UniversalCycles

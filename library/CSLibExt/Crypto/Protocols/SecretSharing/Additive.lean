/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Crypto.Protocols.SecretSharing.Scheme
public import Cslib.Probability.PMF
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Prod

/-!
# Additive secret sharing

Over a finite abelian group $G$, share a secret $z$ among $n = m + 1 \ge 1$ parties by sampling
$m$ independent uniform entries in $G$ and appending $z$ minus their sum. The full sum
recovers $z$, and every proper coalition sees a uniform vector, independently of $z$.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
  (January 2023), Section 22.5.1, Construction 22.1, p. 977, gives the additive sharing step
  over $\mathbb Z_q$ in the generic construction. Here we use any finite abelian group.
-/

public section

open scoped BigOperators

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv uniformOfFintype_prod)

variable {G : Type*} [AddCommGroup G] {m : ℕ}

-- The entries other than `j` parameterize exactly the vectors whose sum is `z`.
private def completeShares (z : G) (j : Fin (m + 1)) :
    (Fin m → G) ≃ {σ : Fin (m + 1) → G // ∑ i, σ i = z} where
  toFun r := ⟨j.insertNth (z - ∑ i, r i) r, by
    rw [Fin.sum_univ_succAbove _ j]
    simp⟩
  invFun σ i := σ.1 (j.succAbove i)
  left_inv r := by
    funext i
    simp
  right_inv σ := by
    apply Subtype.ext
    funext i
    refine Fin.succAboveCases j ?_ (fun k => ?_) i
    · have h := σ.property
      rw [Fin.sum_univ_succAbove _ j] at h
      simpa using (eq_sub_iff_add_eq.mpr h).symm
    · simp

private theorem uniform_map_fst (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    (uniformOfFintype (α × β)).map Prod.fst = uniformOfFintype α := by
  rw [← uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  change (uniformOfFintype α).bind
    (fun a => (uniformOfFintype β).map (Function.const β a)) = _
  simp [PMF.bind_pure]

/-- **Additive $n$-out-of-$n$ secret sharing.** Let $G$ be a finite abelian group and let
$m \in \mathbb{N}$, so there are $n = m + 1 \ge 1$ parties. To share $z \in G$, take $m$ seed
shares $r_i$ and append $z-\sum_i r_i$ as the last share (for $m = 0$, the single share is $z$
and the only proper coalition is empty). For every seed vector the sum of all $n$ shares is $z$.
When the seed vector is uniform on $G^m$ (the entries are independently uniform), for every
proper coalition $S$ the joint view is uniform on $G^S$, hence its entries are independently
uniform and its law is the same for all $z$. The empty coalition has the unique empty view.

Source: Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
Section 22.5.1, Construction 22.1, p. 977 (additive sharing step over $\mathbb Z_q$). -/
theorem additive_sharing_spec [Fintype G] (z : G) :
    (∀ r : Fin m → G, ∑ i, Fin.snoc r (z - ∑ k, r k) i = z) ∧
    (∀ s : Finset (Fin (m + 1)), s ≠ Finset.univ →
      viewDistOf (uniformOfFintype (Fin m → G)) (fun r w => Fin.snoc r (w - ∑ k, r k)) s z =
        uniformOfFintype (s → G)) := by
  classical
  constructor
  · intro r
    rw [Fin.sum_univ_castSucc]
    simp
  · intro s hs
    obtain ⟨j, hj⟩ : ∃ i, i ∉ s := by
      by_contra! h
      exact hs (Finset.eq_univ_of_forall h)
    let p (i : Fin m) : Prop := j.succAbove i ∈ s
    let eS : {i // p i} ≃ s := Equiv.ofBijective (fun i => ⟨j.succAbove i, i.2⟩) (by
      constructor
      · intro a b h
        exact Subtype.ext (Fin.succAbove_right_injective (congrArg Subtype.val h))
      · intro i
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (show (i : Fin (m + 1)) ≠ j from
          fun h => hj (h ▸ i.2))
        have hk' : p k := by
          change j.succAbove k ∈ s
          rw [hk]
          exact i.2
        exact ⟨⟨k, hk'⟩, Subtype.ext hk⟩)
    let split : (Fin m → G) ≃ (s → G) × ({i // ¬ p i} → G) :=
      (Equiv.piEquivPiSubtypeProd p (fun _ => G)).trans
        (Equiv.prodCongr (eS.arrowCongr (Equiv.refl G)) (Equiv.refl _))
    let e := ((completeShares z (Fin.last m)).trans (completeShares z j).symm).trans split
    have hview : (fun (r : Fin m → G) (i : s) =>
        Fin.snoc (α := fun _ => G) r (z - ∑ k, r k) i) = Prod.fst ∘ ⇑e := by
      funext r i
      have hi : j.succAbove (eS.symm i) = i := congrArg Subtype.val (eS.apply_symm_apply i)
      change Fin.snoc (α := fun _ => G) r (z - ∑ k, r k) i =
        Fin.insertNth (α := fun _ => G) (Fin.last m) (z - ∑ k, r k) r (j.succAbove (eS.symm i))
      rw [hi, Fin.insertNth_last']
    rw [viewDistOf, hview, ← PMF.map_comp, uniformOfFintype_map_equiv]
    exact uniform_map_fst _ _

end Cslib.Crypto.Protocols.SecretSharing

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import CSLibExt.Bioinformatics.Sketching.MinHash
import Mathlib.Tactic

/-!
# Minimum-rank sketches of integer-weighted sets

The collision law for integer weights is derived from the unweighted counting law
`Cslib.Bioinformatics.Sketching.MinHash.card_minHash_collision`, through `pick_eq_iff_minHash_eq`
and the layer arithmetic.

## References

* S. Ioffe, *Improved Consistent Sampling, Weighted Minhash and L1 Sketching*
  (ICDM 2010), §3, equation (2) and the
  argument after it, and §3.1 (not read; unverified).
* A. Z. Broder, M. Charikar, A. M. Frieze and M. Mitzenmacher, *Min-wise independent
  permutations*, J. Comput. System Sci. 60 (2000), equations (4) and (5) (not read; unverified).
-/

@[expose] public section
namespace Cslib.Bioinformatics.Sketching.LayeredWeightedMinhash
open Finset Equiv Cslib.Bioinformatics.Sketching.MinHash
variable {X K : Type*} [LinearOrder X]

/-- **Lowest-ranked tag.** For a permutation $\sigma$ of a linearly ordered type $X$ and a
nonempty finite set $S \subseteq X$, `pick σ S hs` is $\sigma^{-1}(\min \sigma(S))$, the element
of $S$ whose image under $\sigma$ is least.

Source: S. Ioffe, *Improved Consistent Sampling, Weighted Minhash and L1 Sketching*
(ICDM 2010), §3.1 (not read; unverified). -/
def pick (σ : Perm X) (S : Finset X) (hs : S.Nonempty) := σ.symm ((S.image σ).min' (hs.image _))

private lemma spec (σ : Perm X) (S : Finset X) (hs : S.Nonempty) (x : X) :
    pick σ S hs = x ↔ x ∈ S ∧ ∀ y ∈ S, σ x ≤ σ y := by
  unfold pick; rw [Equiv.symm_apply_eq,min'_eq_iff]; simp

/-- **Lowest-ranked tags agree exactly when min-hashes agree.** For a permutation $\sigma$ of a
linearly ordered type and nonempty finite sets $S$ and $T$, `pick σ S hs = pick σ T ht` holds
if and only if `minHash σ S = minHash σ T`. -/
theorem pick_eq_iff_minHash_eq (σ : Perm X) (S T : Finset X) (hs : S.Nonempty) (ht : T.Nonempty) :
    pick σ S hs = pick σ T ht ↔ minHash σ S = minHash σ T := by
  have h (U : Finset X) (hu : U.Nonempty) : minHash σ U = ((σ (pick σ U hu) : X) : WithTop X) := by
    unfold minHash pick; rw [Equiv.apply_symm_apply, Finset.coe_min']
  rw [h S hs, h T ht, WithTop.coe_inj, σ.injective.eq_iff]

/-- **Common winner criterion.** For a permutation $\sigma$ of a linearly ordered type and
nonempty finite sets $S$ and $T$, the lowest-ranked elements of $S$ and of $T$ agree if and only
if the lowest-ranked element of $S \cup T$ lies in $S \cap T$.

Source: S. Ioffe, *Improved Consistent Sampling, Weighted Minhash and L1 Sketching*
(ICDM 2010), §3, the argument after equation (2) (not read; unverified). -/
theorem common (σ : Perm X) (S T : Finset X) (hs : S.Nonempty) (ht : T.Nonempty) :
    let x := pick σ (S ∪ T) (hs.mono subset_union_left)
    pick σ S hs = pick σ T ht ↔ x ∈ S ∩ T := by
  intro x
  have W := (spec σ _ (hs.mono (subset_union_left (s₂ := T))) x).mp rfl
  constructor
  · intro e; let z := pick σ T ht; have a := (spec σ S hs z).mp e
    have b := (spec σ T ht z).mp rfl
    have un : x=z := (spec σ _ _ z).mpr ⟨mem_union_left _ a.1, fun i hi ↦
      (mem_union.mp hi).elim (a.2 i) (b.2 i)⟩
    exact un ▸ mem_inter.mpr ⟨a.1,b.1⟩
  · intro e; obtain ⟨xs,xt⟩ := mem_inter.mp e
    exact ((spec σ S hs x).mpr ⟨xs,fun i hi ↦ W.2 i (mem_union_left _ hi)⟩).trans
      ((spec σ T ht x).mpr ⟨xt,fun i hi ↦ W.2 i (mem_union_right _ hi)⟩).symm

/-- **Uniform winning tag.** Let $X$ be a finite linearly ordered type, $S \subseteq X$ nonempty
and $E \subseteq S$. Then $|S|$ times the number of permutations $\sigma$ of $X$ whose
lowest-ranked element of $S$ lies in $E$ equals $|E|$ times the number of all permutations of $X$.

Source: A. Z. Broder, M. Charikar, A. M. Frieze and M. Mitzenmacher, *Min-wise independent
permutations*, J. Comput. System Sci. 60 (2000), equation (4) (not read; unverified). -/
theorem uniform [Fintype X] (S E : Finset X) (hs : S.Nonempty) (sub : E ⊆ S) :
    #S * #{σ : Perm X | pick σ S hs ∈ E} = #E * Fintype.card (Perm X) := by
  let N := fun x ↦ #{σ : Perm X | pick σ S hs=x}
  have eq (a b : X) (ha : a ∈ S) (hb : b ∈ S) : N a=N b := by
    let t := Equiv.swap a b
    have stable (x : X) : x ∈ S → t x ∈ S := by
      intro hx; by_cases xa : x=a <;> by_cases xb : x=b <;>
        simp [t,Equiv.swap_apply_def,xa,xb,ha,hb,hx]
    apply card_equiv (Equiv.mulRight t); intro σ
    simp only [mem_filter,mem_univ,true_and,spec,Equiv.coe_mulRight,Perm.mul_apply]
    have tb : t b=a := Equiv.swap_apply_right ..
    rw [tb]; simp only [ha,hb,true_and]; constructor
    · intro h y hy; exact h _ (stable _ hy)
    · intro h y hy; simpa [t] using h (t y) (stable y hy)
  obtain ⟨a,ha⟩ := (show ∃ a, a ∈ S from hs)
  have mass (D : Finset X) : #{σ : Perm X | pick σ S hs ∈ D} = ∑ x ∈ D, N x := by
    dsimp [N]; simp only [card_filter]; rw [sum_comm]; apply sum_congr rfl; intro σ _; simp
  have event := mass E; have all := mass S
  have wt (σ : Perm X) : pick σ S hs ∈ S := ((spec σ S hs _).mp rfl).1
  rw [filter_true_of_mem (fun σ _ ↦ wt σ),card_univ] at all
  rw [sum_congr rfl fun x hx ↦ eq x a (sub hx) ha,sum_const,smul_eq_mul] at event
  rw [sum_congr rfl fun x hx ↦ eq x a hx ha,sum_const,smul_eq_mul] at all
  rw [event,all]; ring

/-- **Nested tags for integer weights.** For a finite type $K$, a height $H$ and weights
$w : K \to \mathbb{N}$, `layers H w` is the set of tags $(i, j) \in K \times \{0, \dots, H-1\}$
with $j < w(i)$.

Source: S. Ioffe, *Improved Consistent Sampling, Weighted Minhash and L1 Sketching*
(ICDM 2010), §3.1 (not read; unverified). -/
def layers [Fintype K] (H : ℕ) (w : K → ℕ) := univ.filter fun t : K × Fin H ↦ t.2.val < w t.1

/-- **Weighted overlap formula for full tags.** Let $K$ be a finite type, $H$ a natural number,
$K \times \{0, \dots, H-1\}$ linearly ordered, and $v, w : K \to \mathbb{N}$ weights with
$v(i) \le H$ and $w(i) \le H$ for all $i$, such that `layers H v` and `layers H w` are nonempty.
Then $\sum_i \max(v_i, w_i)$ times the number of permutations $\sigma$ of the tags for which
the lowest-ranked tags of `layers H v` and `layers H w` are equal (as tags, key and layer) equals
$\sum_i \min(v_i, w_i)$ times the number of all permutations of the tags.

Source: S. Ioffe, *Improved Consistent Sampling, Weighted Minhash and L1 Sketching*
(ICDM 2010), §3, equation (2), and §3.1 (not read; unverified). -/
theorem weighted [Fintype K] (H : ℕ) [LinearOrder (K × Fin H)] (v w : K → ℕ) (hv : ∀ i, v i ≤ H)
    (hw : ∀ i, w i ≤ H) (ne : (layers H v).Nonempty) (nf : (layers H w).Nonempty) :
    (∑ i, max (v i) (w i)) *
      #{σ : Perm (K × Fin H) | pick σ (layers H v) ne = pick σ (layers H w) nf} =
      (∑ i, min (v i) (w i)) * Fintype.card (Perm (K × Fin H)) := by
  let S := layers H v; let T := layers H w
  have count (u : K → ℕ) (hu : ∀ i, u i ≤ H) : #(layers H u) = ∑ i, u i := by
    simp only [layers,card_filter,Fintype.sum_prod_type]; apply sum_congr rfl; intro i _
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j<u i then 1 else 0) H,← sum_filter]
    have eq : (range H).filter (fun j ↦ j<u i) = range (u i) := by ext j; simp; grind [hu i]
    simp [eq]
  have lo : S ∩ T = layers H (fun i ↦ min (v i) (w i)) := by ext x; simp [S,T,layers,lt_min_iff]
  have hi : S ∪ T = layers H (fun i ↦ max (v i) (w i)) := by ext x; simp [S,T,layers,lt_max_iff]
  have e : univ.filter (fun σ : Perm (K × Fin H) ↦ pick σ S ne = pick σ T nf) =
      univ.filter (fun σ ↦ minHash σ S = minHash σ T) := by
    ext σ; simp only [mem_filter,mem_univ,true_and]; exact pick_eq_iff_minHash_eq σ S T ne nf
  change _ * #{σ : Perm (K × Fin H) | pick σ S ne = pick σ T nf} = _; rw [e]
  rw [← count _ (fun i ↦ max_le (hv i) (hw i)),← hi,
    ← count _ (fun i ↦ (min_le_left ..).trans (hv i)),← lo, mul_comm]
  exact card_minHash_collision S T (ne.mono subset_union_left)

end Cslib.Bioinformatics.Sketching.LayeredWeightedMinhash

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Irreducible
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Minimal

/-!
# The median identity and irredundant joins in distributive lattices

The median identity gives a bound on a meet with a binary join. Applying that bound twice
recovers distributivity. In the finite case, join-primality forces every member of a minimal
join decomposition into irreducibles to belong to any other such decomposition.
-/

public section

namespace MathlibExt.Order

/-- **The median identity characterizes distributivity.** Let $L$ be a lattice, possibly empty.
The distributive law $x \wedge (y \vee z) = (x \wedge y) \vee (x \wedge z)$ holds for all
$x,y,z \in L$ if and only if every $x,y,z \in L$ satisfies the median identity

$$
(x \wedge y) \vee (y \wedge z) \vee (z \wedge x)
= (x \vee y) \wedge (y \vee z) \wedge (z \vee x).
$$

Source: G. Birkhoff, *Lattice Theory*, 3rd ed., AMS Colloquium Publications 25, 1967
(Chapter II). -/
theorem distrib_iff_median_identity (L : Type*) [Lattice L] :
    (∀ x y z : L, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) ↔
      ∀ x y z : L, x ⊓ y ⊔ y ⊓ z ⊔ z ⊓ x = (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x) := by
  constructor
  · intro h x y z
    let _ : DistribLattice L := DistribLattice.ofInfSupLe fun a b c => (h a b c).le
    rw [sup_comm x y, ← sup_inf_left, inf_sup_right, inf_sup_left,
      inf_eq_left.mpr (inf_le_left.trans le_sup_right : x ⊓ z ≤ z ⊔ x),
      inf_comm z x, inf_comm y x, sup_comm (y ⊓ z) (x ⊓ y)]
  · intro h x y z
    have bound (a b c : L) : a ⊓ (b ⊔ c) ≤ a ⊓ b ⊔ a ⊓ c ⊔ b ⊓ c := by
      calc
        _ ≤ (b ⊔ a) ⊓ (a ⊔ c) ⊓ (c ⊔ b) :=
          le_inf (le_inf (inf_le_left.trans le_sup_right) (inf_le_left.trans le_sup_left))
            (inf_le_right.trans_eq (sup_comm b c))
        _ = _ := by rw [← h, inf_comm b a, inf_comm c b]
    refine le_antisymm ?_ le_inf_sup
    -- Meet the bound with `x` and apply it again to absorb the extra term `y ⊓ z`.
    let u := x ⊓ y ⊔ x ⊓ z
    calc
      _ ≤ x ⊓ (u ⊔ y ⊓ z) := le_inf inf_le_left (bound x y z)
      _ ≤ x ⊓ u ⊔ x ⊓ (y ⊓ z) ⊔ u ⊓ (y ⊓ z) := bound x u (y ⊓ z)
      _ ≤ u := sup_le (sup_le inf_le_right ((inf_le_inf_left x inf_le_left).trans le_sup_left))
        inf_le_left

/-- **Unique irredundant join decomposition.** Let $L$ be a finite distributive lattice with
least element $\bot$. An element $p$ is join-irreducible if $p \ne \bot$ and whenever
$p = x \vee y$ with $x,y \in L$, either $p = x$ or $p = y$.

For each $a \in L$ there is exactly one finite set $S$ of join-irreducible elements of $L$
such that $\bigvee S = a$ and $\bigvee T \ne a$ for every proper subset $T$ of $S$.
The empty join is $\bot$, so the decomposition of $\bot$ is the empty set.

Source: B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed.,
Cambridge University Press, 2002 (Chapter 5). -/
theorem existsUnique_irredundant_supIrred_decomposition {L : Type*} [DistribLattice L]
    [OrderBot L] [Finite L] (a : L) :
    ∃! s : Finset L, s.sup id = a ∧ (∀ p ∈ s, SupIrred p) ∧ ∀ t ⊂ s, t.sup id ≠ a := by
  classical
  obtain ⟨s, hs⟩ := exists_minimal_of_wellFoundedLT _ (exists_supIrred_decomposition a)
  obtain ⟨⟨hsa, hirr⟩, hmin⟩ := minimal_iff_forall_lt.mp hs
  have hproper : ∀ t ⊂ s, t.sup id ≠ a :=
    fun _ ht he => hmin ht ⟨he, fun _ hp => hirr (ht.1 hp)⟩
  refine ⟨s, ⟨hsa, fun _ hp => hirr hp, hproper⟩, ?_⟩
  rintro t ⟨hta, ht, htmin⟩
  -- It suffices to find each member of `s` in `t`, since `t` is also irredundant.
  suffices hst : s ⊆ t by
    refine Finset.Subset.antisymm ?_ hst
    by_contra hts
    exact htmin s ⟨hst, hts⟩ hsa
  intro p hp
  -- Join-primality gives `p ≤ q ≤ r`, with `q` in `t` and `r` back in `s`.
  obtain ⟨q, hq, hpq⟩ := (hirr hp).supPrime.le_finset_sup.mp
    ((Finset.le_sup (f := id) hp).trans_eq (hsa.trans hta.symm))
  obtain ⟨r, hr, hqr⟩ := (ht q hq).supPrime.le_finset_sup.mp
    ((Finset.le_sup (f := id) hq).trans_eq (hta.trans hsa.symm))
  have hrp : r = p := by
    by_contra hne
    -- Otherwise `r` would make `p` redundant.
    apply hproper _ (Finset.erase_ssubset hp)
    have hle : p ≤ (s.erase p).sup id :=
      Finset.le_sup_of_le (Finset.mem_erase.mpr ⟨hne, hr⟩) (hpq.trans hqr)
    calc
      _ = id p ⊔ (s.erase p).sup id := (sup_eq_right.mpr hle).symm
      _ = s.sup id := by rw [← Finset.sup_insert, Finset.insert_erase hp]
      _ = a := hsa
  have hpq' : p = q := le_antisymm hpq (hqr.trans_eq hrp)
  exact hpq'.symm ▸ hq

end MathlibExt.Order

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Atoms
public import Mathlib.Order.Ideal

/-!
# Semimodularity and lattices of order ideals

The two covering laws together characterise modularity under the ascending and descending
chain conditions. This applies in particular to lattices of finite length. The proof lifts a
cover of `y ⊓ z` along the interval from `y ⊓ z` to `z` and uses induction upwards on `z`.

For arbitrary lattices, passing to nonempty order ideals preserves and reflects distributivity
and modularity. The distributive law is stated as an identity for the given lattice operations,
since `DistribLattice` bundles the operations together with the law.
-/

public section

/-- **Modularity from upper and lower semimodularity.** Let $L$ be a lattice with no infinite
strictly ascending or strictly descending chain. Write $a \prec b$ if $a < b$ with no element
strictly between them. Then $L$ is modular if and only if it is both upper and lower
semimodular. In other words, the law $(x \vee y) \wedge z = x \vee (y \wedge z)$ for all
$x,y,z \in L$ with $x \le z$ is equivalent to the following condition for all $a,b \in L$:

$$
a \wedge b \prec a \quad\Longleftrightarrow\quad b \prec a \vee b.
$$

The empty lattice is allowed; both laws then hold vacuously.

Source: G. Birkhoff, *Lattice Theory*, 3rd ed., AMS Colloquium Publications 25, 1967
(Chapter II). -/
theorem isModularLattice_iff_upper_and_lower (L : Type*) [Lattice L]
    [WellFoundedLT L] [WellFoundedGT L] :
    IsModularLattice L ↔ IsUpperModularLattice L ∧ IsLowerModularLattice L := by
  refine ⟨fun _ => ⟨inferInstance, inferInstance⟩, ?_⟩
  rintro ⟨hu, hl⟩
  constructor
  intro x y z hxz
  have wf : WellFounded ((· > ·) : L → L → Prop) := wellFounded_gt
  induction z using wf.induction with
  | h z ih =>
    by_cases hyz : y ≤ z
    · rw [inf_eq_left.mpr hyz]
      exact inf_le_left
    obtain ⟨p, hp, hpy⟩ := exists_covBy_le_of_lt (inf_lt_left.mpr hyz)
    -- Joining with p moves each point of [y ⊓ z, z] up by exactly one cover.
    have lift (a : L) (ha : y ⊓ z ≤ a) (haz : a ≤ z) : a ⋖ a ⊔ p := by
      apply covBy_sup_of_inf_covBy_right
      rw [show a ⊓ p = y ⊓ z from (le_inf (inf_le_right.trans hpy)
        (inf_le_left.trans haz)).antisymm (le_inf ha hp.le)]
      exact hp
    have hz := lift z inf_le_right le_rfl
    -- Lower semimodularity prevents the meet with y from rising past p.
    have hmeet : y ⊓ (z ⊔ p) = p := by
      have hp' : p ≤ y ⊓ (z ⊔ p) := le_inf hpy le_sup_right
      have hcov : z ⋖ z ⊔ (y ⊓ (z ⊔ p)) := by
        rwa [show z ⊔ (y ⊓ (z ⊔ p)) = z ⊔ p from
          (sup_le le_sup_left inf_le_right).antisymm (sup_le_sup_left hp' z)]
      have hlow := inf_covBy_of_covBy_sup_left hcov
      rw [inf_left_comm, inf_sup_self] at hlow
      exact ((hlow.eq_or_eq hp.le hp').resolve_left hp.ne').symm
    let a := x ⊔ y ⊓ z
    have haz : a ≤ z := sup_le hxz inf_le_right
    have hle : a ≤ (x ⊔ y) ⊓ z := le_inf (sup_le_sup_left inf_le_left x) haz
    have hbound : (x ⊔ y) ⊓ z ≤ a ⊔ p := calc
      _ ≤ (x ⊔ y) ⊓ (z ⊔ p) := inf_le_inf_left _ hz.le
      _ ≤ x ⊔ y ⊓ (z ⊔ p) := ih _ hz.lt (hxz.trans hz.le)
      _ ≤ a ⊔ p := by rw [hmeet]; exact sup_le_sup_right le_sup_left _
    rcases (lift a le_sup_right haz).eq_or_eq hle hbound with heq | heq
    · exact heq.le
    · have hpz : p ≤ z := le_sup_right.trans (heq.ge.trans inf_le_right)
      exact (hp.lt.not_ge (le_inf hpy hpz)).elim

namespace Order.Ideal

/-- **Distributivity and modularity of the ideal lattice.** Let $L$ be a lattice and let
$\mathcal{I}(L)$ be the lattice of its nonempty lower sets closed under binary joins, ordered by
inclusion. The distributive law $x \wedge (y \vee z) = (x \wedge y) \vee (x \wedge z)$ holds
for all triples in $\mathcal{I}(L)$ if and only if it holds for all triples in $L$.
Likewise, $\mathcal{I}(L)$ is modular if and only if $L$ is modular. In each lattice this means
that $(x \vee y) \wedge z = x \vee (y \wedge z)$ for all triples with $x \le z$.
If $L$ is empty, so is $\mathcal{I}(L)$, and both laws hold vacuously.

Source: G. Grätzer, *Lattice Theory: Foundation*, Birkhäuser, 2011. -/
theorem distributive_and_modular_iff (L : Type*) [Lattice L] :
    ((∀ I J K : Ideal L, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K) ↔
      ∀ x y z : L, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) ∧
    (IsModularLattice (Ideal L) ↔ IsModularLattice L) := by
  -- The principal ideals form a copy of L with both operations unchanged.
  have ple {x y : L} : principal x ≤ principal y ↔ x ≤ y :=
    principal_le_iff.trans mem_principal
  have pinf (x y : L) : principal x ⊓ principal y = principal (x ⊓ y) := by
    refine SetLike.ext fun z => ?_
    rw [mem_inf, mem_principal, mem_principal, mem_principal, le_inf_iff]
  have psup (x y : L) : principal x ⊔ principal y = principal (x ⊔ y) := by
    refine (sup_le (ple.mpr le_sup_left) (ple.mpr le_sup_right)).antisymm ?_
    exact principal_le_iff.mpr (mem_sup.mpr ⟨x, mem_principal_self, y, mem_principal_self, le_rfl⟩)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h x y z
    have heq := h (principal x) (principal y) (principal z)
    simp only [pinf, psup] at heq
    exact (ple.mp heq.le).antisymm (ple.mp heq.ge)
  · intro h I J K
    refine le_antisymm ?_ le_inf_sup
    intro x hx
    obtain ⟨hi, hjk⟩ := mem_inf.mp hx
    obtain ⟨j, hj, k, hk, hle⟩ := mem_sup.mp hjk
    refine mem_sup.mpr ⟨x ⊓ j, mem_inf.mpr ⟨I.lower inf_le_left hi, J.lower inf_le_right hj⟩,
      x ⊓ k, mem_inf.mpr ⟨I.lower inf_le_left hi, K.lower inf_le_right hk⟩, ?_⟩
    rw [← h, inf_eq_left.mpr hle]
  · intro h
    refine ⟨fun {x} y {z} hxz => ?_⟩
    have hle := h.sup_inf_le_assoc_of_le (principal y) (ple.mpr hxz)
    simp only [pinf, psup] at hle
    exact ple.mp hle
  · intro h
    refine ⟨fun {I} J {K} hIK => ?_⟩
    intro x hx
    obtain ⟨hij, hxk⟩ := mem_inf.mp hx
    obtain ⟨i, hi, j, hj, hle⟩ := mem_sup.mp hij
    -- Enlarge x inside K so the modular law applies with i as its lower endpoint.
    have hk : i ⊔ x ∈ K := sup_mem (mem_of_mem_of_le hi hIK) hxk
    exact mem_sup.mpr ⟨i, hi, j ⊓ (i ⊔ x), mem_inf.mpr ⟨J.lower inf_le_left hj,
      K.lower inf_le_right hk⟩, (le_inf hle le_sup_right).trans
        (h.sup_inf_le_assoc_of_le j le_sup_left)⟩

end Order.Ideal

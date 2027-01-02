/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.BurnsidePaqb.CharacterOrthogonality
import MathlibExt.GroupTheory.BurnsidePaqb.CentralCharacter

/-!
# Recovering group algebra coefficients from irreducible actions

Extract the coefficient at $h$ by applying the trace of the regular representation after
translation by $h^{-1}$. On a central idempotent this selects just the irreducible summands
on which the idempotent acts as the identity.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open BurnsidePaqb MonoidAlgebra

variable {G : Type} [Group G] [Fintype G]

private theorem regular_value [DecidableEq G] (g : G) :
    ∑ i : Irr G, Irr.charFun G i 1 * Irr.charFun G i g =
      if g = 1 then (Nat.card G : ℂ) else 0 := by
  by_cases hg : g = 1
  · subst g
    simpa [sq] using sum_deg_sq G
  · rw [ite_eq_right hg]
    exact regular_character_vanishes G g hg

omit [Fintype G] in
private theorem simple_trace (i : Irr G) (g : G) :
    LinearMap.trace ℂ _ ((Irr.repBundle G i).val.ρ g) = Irr.charFun G i g :=
  (Irr.charFun_eq_repBundle_char G i g).symm

/-- **Coefficient inversion by simple representations.** Let $G$ be finite, let $a\in\mathbb C[G]$
and $h\in G$. Then $|G|$ times the coefficient of $h$ in $a$ equals the sum over all simple
complex representations $V_i$, up to isomorphism, of $\dim(V_i)$ times the trace on $V_i$ of
$h^{-1}a$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§4, equations (4.12), (4.14)–(4.17))][dade1971blocknotes]. -/
public theorem coeff_from_irreducible_traces (a : MonoidAlgebra ℂ G) (h : G) :
    (Nat.card G : ℂ) * a.coeff h = ∑ i : Irr G, Irr.charFun G i 1 *
      LinearMap.trace ℂ _ (((Irr.repBundle G i).val.ρ h⁻¹) *
        Representation.asAlgebraHom (Irr.repBundle G i).val.ρ a) := by
  classical
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    have he (i : Irr G) : LinearMap.trace ℂ _ (((Irr.repBundle G i).val.ρ h⁻¹) *
        Representation.asAlgebraHom (Irr.repBundle G i).val.ρ (of ℂ G g)) =
        Irr.charFun G i (h⁻¹ * g) := by
      rw [Representation.asAlgebraHom_of, ← (Irr.repBundle G i).val.ρ.map_mul, simple_trace]
    simp only [he, regular_value]
    simp only [of_apply, coeff_single, Finsupp.single_apply]
    by_cases hg : g = h
    · simp [hg]
    · simp [hg, inv_mul_eq_one, Ne.symm hg]
  | add x y hx hy =>
    simp only [coeff_add, Finsupp.add_apply, map_add, mul_add, Finset.sum_add_distrib, hx, hy]
  | smul r x hx =>
    simp only [coeff_smul, Finsupp.smul_apply, map_smul, mul_smul_comm, smul_eq_mul]
    rw [mul_left_comm _ r, hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm ..

local notation "A[" i "]" => Representation.asAlgebraHom (FDRep.ρ (Subtype.val (Irr.repBundle _ i)))

omit [Fintype G] in
/-- **Irreducible actions separate the complex group algebra.** For a finite group $G$,
two elements of $\mathbb C[G]$ are equal if they induce identical operators in each
irreducible complex representation, one representative per isomorphism class.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§4, (4.6)–(4.8))][dade1971blocknotes]. -/
public theorem eq_of_simple_actions [Finite G] {a b : MonoidAlgebra ℂ G}
    (hab : ∀ i : Irr G, A[i] a = A[i] b) : a = b := by
  let instG : Fintype G := Fintype.ofFinite G
  ext h
  apply mul_left_cancel₀ (NeZero.ne (Nat.card G : ℂ))
  rw [coeff_from_irreducible_traces, coeff_from_irreducible_traces]
  simp_rw [hab]

omit [Fintype G] in
private theorem idempotent_action [Finite G] {a : MonoidAlgebra ℂ G}
    (hc : a ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G)) (ha : IsIdempotentElem a)
    (i : Irr G) : A[i] a = 0 ∨ A[i] a = 1 := by
  let instG : Fintype G := Fintype.ofFinite G
  let V := (Irr.repBundle G i).val
  have hV : CategoryTheory.Simple V := (Irr.repBundle G i).property
  let ρ : Representation ℂ G V := V.ρ
  have hρ : ρ.IsIrreducible := irreducible_of_simple_fdrep G V
  obtain ⟨c, h⟩ := exists_scalar_of_central ρ a (Subalgebra.mem_center_iff.mp hc)
  have he : ρ.asAlgebraHom a = c • 1 := LinearMap.ext (h ·)
  change ρ.asAlgebraHom a = 0 ∨ ρ.asAlgebraHom a = 1
  by_cases hz : c = 0
  · exact Or.inl (by simp [he, hz])
  · apply Or.inr
    have hu : IsUnit (ρ.asAlgebraHom a) := by
      rw [he, ← Algebra.algebraMap_eq_smul_one]
      exact (isUnit_iff_ne_zero.mpr hz).map _
    exact (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp (by
      change ρ.asAlgebraHom a * ρ.asAlgebraHom a = _
      rw [← map_mul, ha.eq])

/-- **Ordinary support of a group-algebra element.** For a finite group $G$ and an element
$a\in\mathbb C[G]$, this is the finite set of isomorphism classes of simple complex
representations on which $a$ acts as the identity operator.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§11, (11.14))][dade1971blocknotes]. -/
public noncomputable def ordinarySupport (a : MonoidAlgebra ℂ G) : Finset (Irr G) := by
  classical
  exact Finset.univ.filter fun i ↦ A[i] a = 1

/-- **Membership in the ordinary support.** A simple complex representation class belongs to the
ordinary support of an element $e\in\mathbb C[G]$ of a finite group algebra if and only if $e$
acts as the identity on its representative.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§11, (11.14))][dade1971blocknotes]. -/
public theorem mem_ordinarySupport_iff {a : MonoidAlgebra ℂ G} {i : Irr G} :
    i ∈ ordinarySupport a ↔ A[i] a = 1 := by classical simp [ordinarySupport]

/-- **Ordinary expansion of a central idempotent.** For a finite group $G$ and a central
idempotent $e\in\mathbb C[G]$, its coefficient at $h\in G$, multiplied by $|G|$, is
$\sum_{\chi}\chi(1)\chi(h^{-1})$, summed over the irreducible characters on whose
representations $e$ acts as the identity.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§4, (4.17); §11, (11.14))][dade1971blocknotes]. -/
public theorem coeff_central_idempotent {e : MonoidAlgebra ℂ G}
    (hc : e ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G)) (he : IsIdempotentElem e) (h : G) :
    (Nat.card G : ℂ) * e.coeff h =
      ∑ i ∈ ordinarySupport e, Irr.charFun G i 1 * Irr.charFun G i h⁻¹ := by
  classical
  rw [coeff_from_irreducible_traces, ordinarySupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : A[i] e = 1
  · simp only [hi, mul_one, simple_trace, ite_eq_left]
  · have hz := (idempotent_action hc he i).resolve_right hi
    rw [ite_eq_right hi, hz, mul_zero, map_zero, mul_zero]

/-- **Stabilizer as an intersection of ordinary kernels.** Let $G$ be a finite group and
$e$ a central idempotent of $\mathbb C[G]$. For $g\in G$, the equality $ge=e$ holds if and
only if $g$ acts as the identity in each simple representation on which $e$ acts as the identity.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§4, (4.7); §13, Proposition 13.28)][dade1971blocknotes]. -/
public theorem fixes_iff_forall_ordinarySupport {e : MonoidAlgebra ℂ G}
    (hc : e ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G)) (he : IsIdempotentElem e) {g : G} :
    of ℂ G g * e = e ↔ ∀ i ∈ ordinarySupport e, (Irr.repBundle G i).val.ρ g = 1 := by
  classical
  constructor
  · intro h i hi
    have hi' : A[i] e = 1 := (Finset.mem_filter.mp hi).2
    simpa only [map_mul, Representation.asAlgebraHom_of, hi', mul_one] using congrArg A[i] h
  · intro h
    apply eq_of_simple_actions
    intro i
    rw [map_mul, Representation.asAlgebraHom_of]
    rcases idempotent_action hc he i with hz | ho
    · rw [hz, mul_zero]
    · rw [h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩), one_mul]

/-- **The trivial constituent of a normalized idempotent.** For a finite group $G$, every
central idempotent of $\mathbb C[G]$ of augmentation one acts as the identity on the
trivial simple representation.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, (13.14))][dade1971blocknotes]. -/
public theorem trivial_mem_ordinarySupport {e : MonoidAlgebra ℂ G}
    (hc : e ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G)) (he : IsIdempotentElem e)
    (ha : lift ℂ ℂ G 1 e = 1) : Irr.triv G ∈ ordinarySupport e := by
  classical
  let j := Irr.triv G
  have htr (a : MonoidAlgebra ℂ G) : LinearMap.trace ℂ _ (A[j] a) = lift ℂ ℂ G 1 a := by
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [Representation.asAlgebraHom_of, simple_trace, Irr.charFun_triv, lift_of]; rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | smul r x hx => rw [map_smul, map_smul, hx, map_smul]
  apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  apply (idempotent_action hc he j).resolve_left
  intro hz
  have habs := htr e
  rw [hz, map_zero, ha] at habs
  exact zero_ne_one habs

end MathlibExt.GroupTheory.GlaubermanZStar

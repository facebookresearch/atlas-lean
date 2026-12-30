/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Torsion groups of unbounded exponent in proper varieties (Kourovka Notebook Problem 17.79)

The construction uses a subgroup of a regular wreath product. The relative positions of two
reflections determine which dihedral factors can contribute large orders to a given element.
-/

module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Nat.Factorial.Basic
import MathlibExt.GroupTheory.BoundedBurnsideProblem
import MathlibExt.GroupTheory.FullSylowBasis.FiniteStage
import MathlibExt.GroupTheory.LinearGroupFreePair.Laws

@[expose] public section

namespace MathlibExt.GroupTheory.TorsionUnboundedExponentProperVarietyKourovka17Problem79Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 17.79 (O.
Macedońska). UnsolvedMath record UM-00701381 (`KOU-17.79`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Torsion: every element has finite order; unbounded exponent: `Monoid.exponent G = 0` (no `n > 0`
with `gⁿ = 1` for all `g`); generating a proper variety: `G` satisfies a nontrivial law, an element
`w ≠ 1` of `FreeGroup ℕ` killed by every homomorphism to `G`.
-/

/-- **Kourovka Problem 17.79 (torsion groups of unbounded exponent in proper varieties).** The
statement, asked by O. Macedońska, that there exists a finitely generated group $G$ in which every
element has finite order, which has unbounded exponent (there is no $n \ge 1$ with $g^n = 1$ for
all $g \in G$), and which satisfies a nontrivial law, that is, some element $w \ne 1$ of the free
group $F$ on countably infinitely many generators is mapped to $1$ by every homomorphism
$F \to G$ (equivalently, $G$ generates a proper variety of groups). -/
def torsionUnboundedExponentProperVariety : Prop :=
  ∃ (G : Type) (_ : Group G), Group.FG G ∧ (∀ g : G, IsOfFinOrder g) ∧ Monoid.exponent G = 0 ∧
    ∃ w : FreeGroup ℕ, w ≠ 1 ∧ ∀ φ : FreeGroup ℕ →* G, φ w = 1

open DihedralGroup RegularWreathProduct
open MathlibExt.GroupTheory.LinearGroupFreePair (Values)
open MathlibExt.GroupTheory.BoundedBurnsideProblemWanted
  (bounded_burnside_problem bounded_burnside_problem_refuted)

private abbrev Lamps := ∀ i : ℕ, DihedralGroup (i + 2)

variable {B : Type} [Group B]

open scoped Classical in
private noncomputable def leftLamp (B : Type) [Group B] : Lamps ≀ᵣ B :=
  ⟨fun x _ => if x = 1 then sr 0 else 1, 1⟩

open scoped Classical in
private noncomputable def rightLamp (z : ℕ ↪ B) : Lamps ≀ᵣ B :=
  ⟨fun x i => if x = z i then sr 1 else 1, 1⟩

private noncomputable def generators (z : ℕ ↪ B) (A : Set B) : Set (Lamps ≀ᵣ B) :=
  inl '' A ∪ {leftLamp B, rightLamp z}

-- The set tracks translates used, not the support of the lamp function.
private def Tracks (z : ℕ ↪ B) (s : Set B) (f : B → Lamps) : Prop :=
  ∀ x i, (x ∉ s → f x i ∈ Subgroup.zpowers (sr 1)) ∧
    (x * (z i)⁻¹ ∉ s → f x i ∈ Subgroup.zpowers (sr 0))

private theorem Tracks.shift {z : ℕ ↪ B} {s : Set B} {f : B → Lamps} (h : Tracks z s f)
    (g : B) : Tracks z ((g⁻¹ * ·) '' s) (fun x => f (g * x)) := by
  intro x i
  refine ⟨fun hx => (h _ i).1 (fun h' => hx ⟨_, h', inv_mul_cancel_left _ _⟩), ?_⟩
  intro hx
  apply (h _ i).2
  rw [mul_assoc]
  exact fun h' => hx ⟨_, h', inv_mul_cancel_left _ _⟩

private theorem finite_subscripts (z : ℕ ↪ B) (A : Set B) {u : Lamps ≀ᵣ B}
    (hu : u ∈ Subgroup.closure (generators z A)) : ∃ s : Set B, s.Finite ∧ Tracks z s u.left := by
  have empty : Tracks z ∅ 1 := fun _ _ => ⟨fun _ => (Subgroup.zpowers _).one_mem,
    fun _ => (Subgroup.zpowers _).one_mem⟩
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with ⟨a, _, rfl⟩ | rfl | rfl
    · exact ⟨∅, Set.finite_empty, empty⟩
    · refine ⟨{1}, Set.finite_singleton _, fun x i => ?_⟩
      by_cases h : x = 1 <;> simp [leftLamp, h, Subgroup.mem_zpowers]
    · refine ⟨{1}, Set.finite_singleton _, fun x i => ?_⟩
      by_cases h : x = z i <;> simp [rightLamp, h, Subgroup.mem_zpowers]
  | one => exact ⟨∅, Set.finite_empty, empty⟩
  | mul u v _ _ hu hv =>
    obtain ⟨s, hs, hf⟩ := hu
    obtain ⟨t, ht, hk⟩ := hv
    have h := hk.shift u.right⁻¹
    rw [inv_inv] at h
    refine ⟨_, hs.union (ht.image (u.right * ·)), fun x i => ?_⟩
    exact ⟨fun hx => Subgroup.mul_mem _ ((hf x i).1 (fun h => hx (.inl h)))
        ((h x i).1 (fun h => hx (.inr h))),
      fun hx => Subgroup.mul_mem _ ((hf x i).2 (fun h => hx (.inl h)))
        ((h x i).2 (fun h => hx (.inr h)))⟩
  | inv u _ hu =>
    obtain ⟨s, hs, hf⟩ := hu
    have h := hf.shift u.right
    exact ⟨_, hs.image _, fun x i => ⟨fun hx => Subgroup.inv_mem _ ((h x i).1 hx),
      fun hx => Subgroup.inv_mem _ ((h x i).2 hx)⟩⟩

-- A coordinate of order greater than two needs both kinds of reflection, so its
-- offset is a quotient of two subscripts. Only finitely many indices can occur.
private theorem Tracks.finiteOrder {z : ℕ ↪ B} {s : Set B} {f : B → Lamps}
    (h : Tracks z s f) (hs : s.Finite) : IsOfFinOrder f := by
  obtain ⟨m, hm⟩ := ((hs.prod hs).image (fun p : B × B => p.1⁻¹ * p.2)
    |>.preimage_embedding z).bddAbove
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨(2 * (m + 2)).factorial, Nat.factorial_pos _, ?_⟩
  funext x i
  change f x i ^ (2 * (m + 2)).factorial = 1
  apply orderOf_dvd_iff_pow_eq_one.mp
  have small (a : ZMod (i + 2)) (ha : f x i ∈ Subgroup.zpowers (sr a)) :
      orderOf (f x i) ∣ 2 := by simpa using orderOf_dvd_of_mem_zpowers ha
  by_cases hx : x ∈ s
  · by_cases hy : x * (z i)⁻¹ ∈ s
    · have hi : i ≤ m := hm (a := i) ⟨(x * (z i)⁻¹, x), ⟨hy, hx⟩, by simp⟩
      refine dvd_trans orderOf_dvd_card ?_
      rw [DihedralGroup.card]
      exact Nat.dvd_factorial (by omega) (by omega)
    · exact (small _ ((h x i).2 hy)).trans (Nat.dvd_factorial (by omega) (by omega))
  · exact (small _ ((h x i).1 hx)).trans (Nat.dvd_factorial (by omega) (by omega))

/--
There is a finitely generated group whose elements all have finite order, yet no single positive
power sends every element to the identity. Some nonidentity word in `FreeGroup ℕ` maps to the
identity under every homomorphism into this group.

Source: E. I. Khukhro and
V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 17.79 (O. Macedońska); resolution: V.
S. Atabekyan, Infinite simple groups satisfying an identity, Dep. VINITI no. 5381-V86, Moscow, 1986
(Russian); D. Osin, letter of 31 August 2013, as recorded in the Kourovka Archive, Kourovka Archive,
Problem 17.79
(central extension in Osin's example: Ashmanov-Olshanskii).
-/
public theorem torsionUnboundedExponentProperVariety_holds :
    torsionUnboundedExponentProperVariety := by
  have h := bounded_burnside_problem_refuted
  unfold bounded_burnside_problem at h
  push Not at h
  obtain ⟨B, _, hfg, n, hn, hpow, _⟩ := h
  obtain ⟨A, hA, hfin⟩ := Group.fg_iff.mp hfg
  let z := Infinite.natEmbedding B
  let G := Subgroup.closure (generators z A)
  have killed (u : Lamps ≀ᵣ B) : (u ^ n).right = 1 := by
    change rightHom (u ^ n) = 1
    rw [map_pow, hpow]
  refine ⟨G, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
    exact ⟨_, rfl, (hfin.image _).union ((Set.finite_singleton _).insert _)⟩
  · intro u
    obtain ⟨s, hs, h⟩ := finite_subscripts z A (G.pow_mem u.property n)
    obtain ⟨k, hk, he⟩ := (h.finiteOrder hs).exists_pow_eq_one
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n * k, mul_pos hn hk, Subtype.ext ?_⟩
    change u.val ^ (n * k) = 1
    rw [pow_mul]
    apply RegularWreathProduct.ext
    · funext x
      rw [FullSylowBasis.base_pow (killed _) k x]
      exact congrFun he x
    · change rightHom _ = 1
      rw [map_pow, rightHom_eq_right, killed, one_pow]
  · -- At index d translate the first lamp to meet the second one at z d.
    have shifts : ∀ x : B, inl x ∈ G := by
      have h : Subgroup.closure A ≤ G.comap inl := (Subgroup.closure_le _).mpr
        fun a ha => Subgroup.subset_closure (Or.inl ⟨a, ha, rfl⟩)
      rw [hA] at h
      exact fun x => h (Subgroup.mem_top x)
    have hl : leftLamp B ∈ G := Subgroup.subset_closure (Or.inr (Or.inl rfl))
    have hr : rightLamp z ∈ G := Subgroup.subset_closure (Or.inr (Or.inr rfl))
    apply Monoid.exponent_eq_zero_iff_forall.mpr
    intro d hd
    let u := inl (z d) * leftLamp B * inl (z d)⁻¹ * rightLamp z
    have hu : u ∈ G := G.mul_mem (G.mul_mem (G.mul_mem (shifts _) hl) (shifts _)) hr
    have hu' : u.right = 1 := by simp [u, leftLamp, rightLamp]
    have hit : u.left (z d) d = r 1 := by simp [u, leftLamp, rightLamp]
    refine ⟨⟨u, hu⟩, fun he => ?_⟩
    have he' : u ^ d = 1 := congrArg Subtype.val he
    have hc : (u ^ d).left (z d) d = 1 := by rw [he']; rfl
    rw [FullSylowBasis.base_pow hu', Pi.pow_apply, hit] at hc
    exact pow_ne_one_of_lt_orderOf hd.ne' (by rw [orderOf_r_one]; omega) hc
  · -- All (2n)th powers lie in the product of rotation subgroups.
    obtain ⟨w, hw, hne⟩ := Values.exists_ne_one (mul_pos hn (by decide : 0 < 2)) 1
    refine ⟨w, hne, fun φ => ?_⟩
    suffices ∀ v ∈ Values G (n * 2) 1, v = 1 from this _ (Values.map hw φ)
    rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    rw [commutatorElement_eq_one_iff_mul_comm]
    apply Subtype.ext
    change x.val ^ (n * 2) * y.val ^ (n * 2) = y.val ^ (n * 2) * x.val ^ (n * 2)
    rw [pow_mul, pow_mul]
    have h (u : Lamps ≀ᵣ B) : ((u ^ n) ^ 2).right = 1 := by simp [sq, killed]
    apply RegularWreathProduct.ext
    · funext b i
      simp only [mul_left, Pi.mul_apply, h, inv_one, one_mul, FullSylowBasis.base_pow (killed _),
        Pi.pow_apply]
      cases (x.val ^ n).left b i <;> cases (y.val ^ n).left b i <;> simp [sq, add_comm]
    · simp only [mul_right, h]

end MathlibExt.GroupTheory.TorsionUnboundedExponentProperVarietyKourovka17Problem79Wanted

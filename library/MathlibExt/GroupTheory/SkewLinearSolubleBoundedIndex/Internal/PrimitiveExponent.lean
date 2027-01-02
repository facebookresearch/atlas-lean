/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.PrimeOrbit
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.PrimitiveAction

/-!
# The orders of the automorphisms given by a finite matrix group

Let `L` be a field in the `n × n` matrices over a division ring, `n ≠ 0`, and an extension of a
field `Z` of characteristic zero. Let a finite group `G` act on `L` by conjugation through a
homomorphism `ρ` to the invertible `n × n` matrices, giving a homomorphism `φ` to the automorphisms
of `L` over `Z`. Let `p` be a prime and suppose the following.

* The image of `φ` is a `p`-group, and `ρ` maps the kernel of `φ` into `L`.
* Only the elements of `Z` are fixed by all `φ g`, and every `φ g ≠ 1` moves a root of unity in `L`.
* The orders `p ^ b` of elements of `Z` with `b ≤ j` are at most `J`, and `J < p ^ j`.

Then every `φ g` has order at most `8 * n * J` (`primitive_exponent_bound`).

If the roots of unity of `p`-power order that `φ g` fixes have order at most `J`, the identity case
is immediate; otherwise apply `prime_orbit_bound` to a lift of `φ g` of `p`-power order. If not,
`φ g` fixes a root of unity `x` whose order is the least power of `p` above `J`. As `Z` has no such
element, some `φ y` moves `x`; then `φ y` and `φ (y * g)` both move `x`, the bound holds for them,
and hence for `φ g`, since all these automorphisms commute and have orders that are powers of `p`.
-/

noncomputable section
namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

variable {Z G L E : Type} [Field Z] [Group G] [Field L] [Algebra Z L] [DivisionRing E]
  {p n J j B : ℕ}

private lemma lift_p_power [Finite G] {U : Type} [Group U] (hp : p.Prime) (φ : G →* U)
    (g : G) {t : ℕ} (hg : orderOf (φ g) = p ^ t) :
    ∃ y : G, φ y = φ g ∧ ∃ a : ℕ, y ^ p ^ a = 1 := by
  let a := (orderOf g).factorization p
  let m := orderOf g / p ^ a
  have hcop : m.Coprime (orderOf (φ g)) := by
    rw [hg]
    exact (Nat.coprime_ordCompl hp (orderOf_pos g).ne').symm.pow_right _
  obtain ⟨u, hu⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨(g ^ m) ^ u, by rw [map_pow, map_pow]; exact hu, a, ?_⟩
  have hm : p ^ a * m = orderOf g := Nat.ordProj_mul_ordCompl_eq_self _ _
  rw [pow_right_comm (g ^ m) u (p ^ a), ← pow_mul g m (p ^ a), mul_comm m, hm,
    pow_orderOf_eq_one, one_pow]

private lemma order_in_range (hp : p.Prime) (φ : G →* Gal(L/Z))
    (hQ : IsPGroup p φ.range) (g : G) : ∃ t : ℕ, orderOf (φ g) = p ^ t := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := IsPGroup.iff_orderOf.mp hQ (φ.rangeRestrict g)
  exact ⟨t, (orderOf_injective φ.range.subtype φ.range.subtype_injective _).trans ht⟩

private lemma bound_of_movement (hp : p.Prime) (φ : G →* Gal(L/Z)) (hQ : IsPGroup p φ.range)
    (ht : ∀ g : G, φ g ≠ 1 → ∃ x : L, 0 < orderOf x ∧ φ g x ≠ x)
    (hf : ∀ x : L, (∀ g, φ g x = x) → ∃ a : Z, algebraMap Z L a = x)
    (hJ : ∀ b ≤ j, (∃ ζ : Z, orderOf ζ = p ^ b) → p ^ b ≤ J) (hbig : J < p ^ j)
    (hgood : ∀ g : G, (∀ (ε : L) (s : ℕ), orderOf ε = p ^ s → φ g ε = ε → p ^ s ≤ J) →
      orderOf (φ g) ≤ B) (g : G) : orderOf (φ g) ≤ B := by
  classical
  have hex : ∃ b : ℕ, J < p ^ b := ⟨j, hbig⟩
  let b := Nat.find hex
  have hb : J < p ^ b := Nat.find_spec hex
  have hbj : b ≤ j := Nat.find_min' hex hbig
  have hnd : ¬ ∃ ζ : Z, orderOf ζ = p ^ b := fun h => hb.not_ge (hJ _ hbj h)
  have red (ε : L) (s : ℕ) (hε : orderOf ε = p ^ s) (hgt : J < p ^ s) : p ^ b ∣ orderOf ε := by
    rw [hε]
    exact pow_dvd_pow p (Nat.find_min' hex hgt)
  have hbound (x : L) (hx : orderOf x = p ^ b) (y : G) (hy : φ y x ≠ x) :
      orderOf (φ y) ≤ B := by
    apply hgood y
    intro ε s hε he
    by_contra! hgt
    have : NeZero (orderOf ε) := ⟨hε.symm ▸ pow_ne_zero _ hp.ne_zero⟩
    have hdiv : orderOf x ∣ orderOf ε := hx.symm ▸ red ε s hε hgt
    obtain ⟨i, _, hi⟩ := (IsPrimitiveRoot.orderOf ε).eq_pow_of_pow_eq_one
      (orderOf_dvd_iff_pow_eq_one.mp hdiv)
    exact hy (by rw [← hi, map_pow, he])
  by_cases h : ∀ (ε : L) (s : ℕ), orderOf ε = p ^ s → φ g ε = ε → p ^ s ≤ J
  · exact hgood g h
  push Not at h
  obtain ⟨ε, s, hε, he, hgt⟩ := h
  let x := ε ^ (orderOf ε / p ^ b)
  have hx : orderOf x = p ^ b := orderOf_pow_orderOf_div
    (by rw [hε]; exact pow_ne_zero _ hp.ne_zero) (red ε s hε hgt)
  have hxg : φ g x = x := by unfold x; rw [map_pow, he]
  obtain ⟨y, hy⟩ : ∃ y : G, φ y x ≠ x := by
    by_contra! hfix
    obtain ⟨z, hz⟩ := hf x hfix
    apply hnd
    exact ⟨z, by rw [← orderOf_injective (algebraMap Z L).toMonoidHom
      (algebraMap Z L).injective, ← hx, ← hz]; rfl⟩
  have hy' : φ (y * g) x ≠ x := by rw [map_mul, AlgEquiv.mul_apply, hxg]; exact hy
  obtain ⟨a, ha⟩ := order_in_range hp φ hQ y
  obtain ⟨c, hc⟩ := order_in_range hp φ hQ (y * g)
  let m := max a c
  have hm : p ^ m ≤ B := by
    rcases le_total a c with h | h
    · rw [show m = c from max_eq_right h, ← hc]; exact hbound x hx _ hy'
    · rw [show m = a from max_eq_left h, ← ha]; exact hbound x hx _ hy
  have h₁ : φ y ^ p ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (by rw [ha]; exact pow_dvd_pow _ (le_max_left a c))
  have h₂ : φ (y * g) ^ p ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (by rw [hc]; exact pow_dvd_pow _ (le_max_right a c))
  rw [map_mul, (commute_of_torsion_action φ ht y g).mul_pow, h₁, one_mul] at h₂
  exact (Nat.le_of_dvd (pow_pos hp.pos _) (orderOf_dvd_of_pow_eq_one h₂)).trans hm

-- Every `φ g` has order at most `8 * n * J`.
public theorem primitive_exponent_bound [CharZero Z] [Finite G] [NeZero n]
    (hp : p.Prime) (ρ : G →* (Matrix (Fin n) (Fin n) E)ˣ) (ι : L →+* Matrix (Fin n) (Fin n) E)
    (φ : G →* Gal(L/Z)) (hQ : IsPGroup p φ.range)
    (hk : ∀ a ∈ φ.ker, ∃ x, ι x = (ρ a).val)
    (hu : ∀ g x, (ρ g).val * ι x = ι (φ g x) * (ρ g).val)
    (ht : ∀ g : G, φ g ≠ 1 → ∃ x : L, 0 < orderOf x ∧ φ g x ≠ x)
    (hf : ∀ x : L, (∀ g, φ g x = x) → ∃ a : Z, algebraMap Z L a = x)
    (hJ : ∀ b ≤ j, (∃ ζ : Z, orderOf ζ = p ^ b) → p ^ b ≤ J) (hbig : J < p ^ j) :
    ∀ g : G, orderOf (φ g) ≤ 8 * n * J := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap Z L).injective
  refine bound_of_movement hp φ hQ ht hf hJ hbig ?_
  intro g hg
  obtain ⟨t, htg⟩ := order_in_range hp φ hQ g
  rw [htg]
  cases t with
  | zero =>
    have hj := hJ 0 (Nat.zero_le j) ⟨1, by simp⟩
    rw [pow_zero] at hj ⊢
    exact Nat.mul_pos (Nat.mul_pos (by decide) (NeZero.pos n)) hj
  | succ t =>
    obtain ⟨y, hy, a, ha⟩ := lift_p_power hp φ g htg
    have ho : φ g ^ p ^ (t + 1) = 1 := by rw [← htg, pow_orderOf_eq_one]
    have hm : y ^ p ^ (t + 1) ∈ φ.ker := by rw [MonoidHom.mem_ker, map_pow, hy, ho]
    obtain ⟨ε, he⟩ := hk _ hm
    have hval : (ρ y).val ^ p ^ (t + 1) = ι ε := by rw [he, map_pow, Units.val_pow_eq_pow_val]
    have hε : ε ^ p ^ a = 1 := by
      apply ι.injective
      rw [map_pow, he, ← Units.val_pow_eq_pow_val, ← map_pow, pow_right_comm y, ha,
        one_pow, map_one, map_one, Units.val_one]
    obtain ⟨s, _, hεs⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hε)
    have hfix : φ g ε = ε := by
      apply ι.injective
      apply (ρ y).isUnit.mul_left_inj.mp
      rw [← hy, ← hu, ← hval]
      exact (Commute.self_pow _ _).eq
    have hn : φ (g ^ p ^ t) ≠ 1 := by
      rw [map_pow]
      intro h
      have hd := orderOf_dvd_of_pow_eq_one h
      rw [htg] at hd
      exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self t)).not_ge
        (Nat.le_of_dvd (pow_pos hp.pos _) hd)
    obtain ⟨x, hx, hm⟩ := ht _ hn
    refine (prime_orbit_bound hp ι (ρ y) (φ g).toRingEquiv ε (fun z => ?_) hval hεs
      (by rw [toRingEquiv_pow, ho]; rfl) ⟨x, hx, ?_⟩).trans
      (Nat.mul_le_mul_left _ (hg ε s hεs hfix))
    · exact (hu y z).trans (by rw [hy]; rfl)
    · rw [toRingEquiv_pow]
      rw [map_pow] at hm
      exact hm

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

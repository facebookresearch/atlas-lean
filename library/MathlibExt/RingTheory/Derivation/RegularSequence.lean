/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Derivation.IteratedLeibniz
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.LinearCombination

/-!
# Regular sequences from dual derivations

In a Noetherian local algebra over a characteristic-zero field, a family
of nonunits admitting dual derivations is weakly regular in every finite
injective order. Modulo the ideal of preceding elements, a section killed
by the next element is divisible by every power of that element. This
follows by repeated differentiation, then Krull intersection gives zero.
-/

@[expose] public section

namespace Derivation

open Ideal Function

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
  (D : Derivation k R R) {x a : R} {J : Ideal R}

/-- For a derivation taking `x` to one and preserving an ideal containing
`x * a`, differentiating `n + 1` times yields the two remaining terms
of `Derivation.iterate_mul` modulo the ideal. -/
theorem iterate_mul_mem (hx : D x = 1) (hJ : ∀ b ∈ J, D b ∈ J)
    (hz : x * a ∈ J) (n : ℕ) :
    x * D^[n + 1] a + ((n + 1 : ℕ) : R) * D^[n] a ∈ J := by
  have h : ∀ m : ℕ, D^[m] (x * a) ∈ J := by
    intro m
    induction m with
    | zero => exact hz
    | succ m ih => rw [iterate_succ_apply']; exact hJ _ ih
  specialize h (n + 1)
  rw [D.iterate_mul] at h
  let S : Finset (ℕ × ℕ) := {(0, n + 1), (1, n)}
  have hs : S ⊆ Finset.antidiagonal (n + 1) := by
    simp [S, Finset.insert_subset_iff, Finset.mem_antidiagonal, add_comm]
  rw [← Finset.sum_subset hs] at h
  · simpa [S, hx, nsmul_eq_mul] using h
  · rintro ⟨i, j⟩ hij hn
    simp [S, Finset.mem_antidiagonal] at hij hn
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    simp [hx, iterate_succ_apply, iterate_fixed]

variable [CharZero k]

/-- Over a characteristic-zero field, suppose `D x = 1` and `D` preserves
an ideal `J`. If `x * a ∈ J`, the class of `a` modulo `J` is divisible by
every natural power of the class of `x`. -/
theorem pow_dvd_quotient (hx : D x = 1) (hJ : ∀ b ∈ J, D b ∈ J)
    (hz : x * a ∈ J) (n : ℕ) :
    (Ideal.Quotient.mk J x) ^ n ∣ Ideal.Quotient.mk J a := by
  let f := Ideal.Quotient.mk J
  suffices h : ∃ c : R ⧸ J, f a = c * (f x) ^ n * f (D^[n] a) by
    obtain ⟨c, hc⟩ := h
    exact ⟨c * f (D^[n] a), hc.trans (by dsimp [f]; ring)⟩
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨c, h⟩ := ih
    let u := algebraMap k (R ⧸ J) (((n + 1 : ℕ) : k)⁻¹)
    have hu : u * ((n + 1 : ℕ) : R ⧸ J) = 1 := by
      dsimp [u]
      have hne : ((n + 1 : ℕ) : k) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      rw [← _root_.map_natCast (algebraMap k (R ⧸ J)), ← map_mul, inv_mul_cancel₀ hne, map_one]
    refine ⟨-c * u, ?_⟩
    have hs : f (x * D^[n + 1] a + ((n + 1 : ℕ) : R) * D^[n] a) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (D.iterate_mul_mem hx hJ hz n)
    rw [map_add, map_mul, map_mul, _root_.map_natCast] at hs
    rw [pow_succ]
    linear_combination h + c*u*(f x)^n*hs - c*(f x)^n*f (D^[n] a)*hu

variable [IsNoetherianRing R] [IsLocalRing R]

/-- In a Noetherian local algebra over a characteristic-zero field, a
nonunit taken to one by a derivation is regular modulo every ideal
preserved by the derivation. Use `Ideal.iInf_pow_eq_bot_of_isLocalRing`
in the quotient. -/
theorem isSMulRegular_quotient (hx : D x = 1) (hu : ¬IsUnit x)
    (hJ : ∀ b ∈ J, D b ∈ J) : IsSMulRegular (R ⧸ J) x := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro b hb
  by_cases ht : J = ⊤
  · simp [ht]
  have := Ideal.Quotient.nontrivial_iff.mpr ht
  let f := Ideal.Quotient.mk J
  have : IsLocalRing (R ⧸ J) := .of_surjective' f Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective f Ideal.Quotient.mk_surjective
  have := isNoetherianRing_of_surjective R _ f Ideal.Quotient.mk_surjective
  have h : Ideal.span {f x} ≠ ⊤ :=
    fun e => hu (IsLocalHom.map_nonunit x (Ideal.span_singleton_eq_top.mp e))
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ h, Ideal.mem_iInf]
  intro n
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact D.pow_dvd_quotient hx hJ hb n

omit [CharZero k] [IsNoetherianRing R] [IsLocalRing R] in
/-- If a derivation kills a generating set it preserves the generated
ideal, by `Submodule.span_induction` and the Leibniz rule. -/
lemma mem_span_of_vanish {s : Set R} (hs : ∀ y ∈ s, D y = 0) (b : R) (hb : b ∈ Ideal.span s) :
    D b ∈ Ideal.span s := by
  induction hb using Submodule.span_induction with
  | mem y h => rw [hs y h]; exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r y hy ih =>
    rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y]
    exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_left _ _ hy)

/-- Let a family of nonunits in a Noetherian local algebra over a
characteristic-zero field admit derivations pairing to one on equal indices
and zero otherwise. Every finite injective enumeration is weakly regular. -/
theorem isWeaklyRegular_of_dual {ι : Type*} (v : ι → R) (D : ι → Derivation k R R)
    (hu : ∀ i, ¬IsUnit (v i)) (hd : ∀ i, D i (v i) = 1)
    (hz : ∀ i j, i ≠ j → D i (v j) = 0)
    {n : ℕ} (e : Fin n → ι) (he : Injective e) :
    RingTheory.Sequence.IsWeaklyRegular R (List.ofFn fun j => v (e j)) := by
  constructor
  intro i hi
  rw [List.getElem_ofFn]
  let z : Fin n := ⟨i, by simpa using hi⟩
  let J := Ideal.ofList ((List.ofFn fun j => v (e j)).take i)
  have hJ : J • (⊤ : Submodule R R) = J := by
    rw [smul_eq_mul, ← Ideal.one_eq_top, mul_one]
  rw [hJ]
  apply (D (e z)).isSMulRegular_quotient (hd (e z)) (hu (e z))
  apply (D (e z)).mem_span_of_vanish
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hy
  rw [List.getElem_ofFn]
  apply hz
  intro h
  have := congrArg Fin.val (he h)
  dsimp [z] at this
  omega

end Derivation

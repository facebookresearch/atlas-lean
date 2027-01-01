/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.FiniteRingFiniteBasis.MatrixGenerators

import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Exponent
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# A finite unital envelope and its semisimple quotient

The image of a non-unital finite ring in the semisimple quotient of its finite unitization is
an ideal. Isolating coordinate axes shows it is the product of the factors on which it has
nonzero image, without requiring the original ring to contain their identities.
-/

namespace MathlibExt.Algebra.FiniteRingFiniteBasis

private theorem envelope (R : Type) [NonUnitalRing R] [Finite R] :
    ∃ (U : Type) (_ : Ring U) (_ : Finite U) (j : R →ₙ+* U), Function.Injective j ∧
      (∀ u a, ∃ b, j b = u * j a) ∧ ∀ u a, ∃ b, j b = j a * u := by
  let n := AddMonoid.exponent R
  let instN : NeZero n := ⟨AddMonoid.exponent_ne_zero_of_finite⟩
  let instM : Module (ZMod n) R := AddCommGroup.zmodModule (AddMonoid.exponent_nsmul_eq_zero)
  let instT : IsScalarTower (ZMod n) R R :=
    ⟨fun z a b => ZMod.map_smul (AddMonoidHom.mulRight b) z a⟩
  let instC : SMulCommClass (ZMod n) R R :=
    ⟨fun z a b => (ZMod.map_smul (AddMonoidHom.mulLeft a) z b).symm⟩
  let U := Unitization (ZMod n) R
  let j : R →ₙ+* U :=
    { toFun := Unitization.inr, map_mul' := Unitization.inr_mul (ZMod n),
      map_zero' := Unitization.inr_zero (ZMod n), map_add' := Unitization.inr_add (ZMod n) }
  refine ⟨U, inferInstance, Finite.of_injective _ Unitization.toProd_injective, j,
    Unitization.inr_injective, ?_, ?_⟩
  · intro u a
    exact ⟨(u * j a).snd, Unitization.ext (mul_zero u.fst).symm rfl⟩
  · intro u a
    exact ⟨(j a * u).snd, Unitization.ext (zero_mul u.fst).symm rfl⟩

private theorem nil_kernel {R U : Type} [NonUnitalRing R] [Ring U] [Finite U] (j : R →ₙ+* U)
    (inj : Function.Injective j) : ∃ N : ℕ, ∀ a, j a ∈ Ring.jacobson U →
      ∀ l : List R, (∀ b ∈ l, j b ∈ Ring.jacobson U) → N ≤ l.length + 1 →
        l.foldl (· * ·) a = 0 := by
  let I := Ring.jacobson U
  obtain ⟨N, hn⟩ := IsArtinianRing.isNilpotent_jacobson U
  refine ⟨N, ?_⟩
  intro a ha l hl hlen
  have incl (s : List R) (hs : ∀ b ∈ s, j b ∈ I) (k : ℕ) (v : R) (hv : j v ∈ I ^ k) :
      j (s.foldl (· * ·) v) ∈ I ^ (k + s.length) := by
    induction s generalizing k v with
    | nil => simpa only [List.foldl_nil, List.length_nil, Nat.add_zero] using hv
    | cons b s ih =>
      have hb : j (v * b) ∈ I ^ (k + 1) := by
        rw [map_mul, Submodule.pow_succ]
        exact Ideal.mul_mem_mul hv (hs b List.mem_cons_self)
      have hh := ih (fun t ht => hs t (List.mem_cons_of_mem _ ht)) (k + 1) (v * b) hb
      simpa only [List.foldl_cons, List.length_cons, Nat.add_right_comm k 1, Nat.add_assoc] using hh
  have mem := incl l hl 1 a (by rw [Submodule.pow_one]; exact ha)
  have hm := Ideal.pow_le_pow_right (I := I) (show N ≤ 1 + l.length by omega) mem
  change I ^ N = 0 at hn
  rw [hn] at hm
  exact inj ((Ideal.mem_bot.mp hm).trans (map_zero j).symm)

private theorem active_factors {R ι : Type} [NonUnitalRing R] [Finite ι]
    (Q : ι → Type) [∀ i, Ring (Q i)] [∀ i, IsSimpleRing (Q i)]
    (ψ : R →ₙ+* (∀ i, Q i))
    (left : ∀ u a, ∃ b, ψ b = u * ψ a) (right : ∀ u a, ∃ b, ψ b = ψ a * u) :
    ∃ (s : Finset ι) (φ : R →ₙ+* (∀ i : s, Q i.val)), Function.Surjective φ ∧
      ∀ b, φ b = 0 ↔ ψ b = 0 := by
  classical
  let instI : Fintype ι := Fintype.ofFinite ι
  let axis (i : ι) : TwoSidedIdeal (Q i) := TwoSidedIdeal.mk' (Set.range (fun b => ψ b i))
    ⟨0, congrFun (map_zero ψ) i⟩
    (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, congrFun (map_add ψ a b) i⟩)
    (by rintro _ ⟨a, rfl⟩; exact ⟨-a, congrFun (map_neg ψ a) i⟩)
    (by rintro a _ ⟨b, rfl⟩; obtain ⟨v, hv⟩ := left (Pi.single i a) b
        exact ⟨v, by simp [hv]⟩)
    (by rintro _ a ⟨b, rfl⟩; obtain ⟨v, hv⟩ := right (Pi.single i a) b
        exact ⟨v, by simp [hv]⟩)
  let s := Finset.univ.filter (fun i => axis i = ⊤)
  let φ : R →ₙ+* (∀ i : s, Q i.val) :=
    { toFun := fun b i => ψ b i.val, map_zero' := funext fun i => congrFun (map_zero ψ) i.val,
      map_add' a b := funext fun i => congrFun (map_add ψ a b) i.val,
      map_mul' a b := funext fun i => congrFun (map_mul ψ a b) i.val }
  have mem (i : ι) (v : Q i) : v ∈ axis i ↔ ∃ b, ψ b i = v := TwoSidedIdeal.mem_mk' ..
  have supported (i : s) (a : Q i.val) : ∃ b, ψ b = Pi.single i.val a := by
    have ht : axis i.val = ⊤ := (Finset.mem_filter.mp i.prop).2
    obtain ⟨v, hv⟩ := (mem i.val a).mp (by rw [ht]; trivial)
    obtain ⟨b, hb⟩ := left (Pi.single i.val 1) v
    refine ⟨b, ?_⟩
    ext t
    by_cases eq : t = i.val
    · subst t; simp [hb, hv]
    · simp [hb, Pi.single_eq_of_ne eq]
  refine ⟨s, φ, ?_, ?_⟩
  · intro y
    choose b hb using fun i : s => supported i (y i)
    refine ⟨∑ i, b i, funext fun i => ?_⟩
    change ψ (∑ i, b i) i.val = y i
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [hb]
    · intro j _ h
      rw [hb, Pi.single_eq_of_ne (fun e => h (Subtype.ext e.symm))]
    · simp
  · intro b
    constructor
    · intro hz
      ext i
      by_cases h : i ∈ s
      · exact congrFun hz ⟨i, h⟩
      · have hb : axis i = ⊥ := (eq_bot_or_eq_top _).resolve_right (by simpa [s] using h)
        have hm := (mem i (ψ b i)).mpr ⟨b, rfl⟩
        rw [hb] at hm
        exact hm
    · intro hz
      exact funext fun i => congrFun hz i.val

/-- **Finite rings have a matrix-product quotient with nilpotent kernel.** A finite associative
ring $R$, even without a unit, surjects onto a finite product of nonzero unital rings generated
by at most four elements each as non-unital rings. The kernel is nilpotent: for some $N$, all
products of at least $N$ kernel elements vanish. The factors used are full matrix rings over
finite fields; the product can be empty, as it is for a nilpotent ring.

Source: [A. A. Iskander, *The radical in ring varieties* (§3)][iskander1977radical]
for semisimple quotients; the non-unital passage uses a finite unitization. -/
public theorem exists_nilpotent_kernel_product (R : Type) [NonUnitalRing R] [Finite R] :
    ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Type) (_ : ∀ i, Ring (Q i)) (_ : ∀ i, Nontrivial (Q i))
      (φ : R →ₙ+* (∀ i, Q i)), Function.Surjective φ ∧
      (∀ i, ∃ E : Finset (Q i), E.card ≤ 4 ∧ NonUnitalSubring.closure (E : Set (Q i)) = ⊤) ∧
        ∃ N : ℕ, ∀ a, φ a = 0 → ∀ l : List R, (∀ b ∈ l, φ b = 0) → N ≤ l.length + 1 →
          l.foldl (· * ·) a = 0 := by
  classical
  obtain ⟨U, instU, finU, j, inj, lmul, rmul⟩ := envelope R
  let I := Ring.jacobson U
  let π := Ideal.Quotient.mk I
  obtain ⟨n, D, d, instD, pos, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing
    (U ⧸ Ring.jacobson U)
  let Q (i : Fin n) := Matrix (Fin (d i)) (Fin (d i)) (D i)
  let h := e.toRingHom.comp π
  have onto : Function.Surjective h := e.surjective.comp Ideal.Quotient.mk_surjective
  let ψ : R →ₙ+* (∀ i, Q i) := (h : U →ₙ+* (∀ i, Q i)).comp j
  have le (u : ∀ i, Q i) (a : R) : ∃ b, ψ b = u * ψ a := by
    obtain ⟨v, rfl⟩ := onto u
    obtain ⟨b, hb⟩ := lmul v a
    exact ⟨b, (congrArg h hb).trans (map_mul h _ _)⟩
  have ri (u : ∀ i, Q i) (a : R) : ∃ b, ψ b = ψ a * u := by
    obtain ⟨v, rfl⟩ := onto u
    obtain ⟨b, hb⟩ := rmul v a
    exact ⟨b, (congrArg h hb).trans (map_mul h _ _)⟩
  obtain ⟨s, φ, surj, ker⟩ := active_factors Q ψ le ri
  have fp : Finite (∀ i, Q i) := Finite.of_surjective h onto
  have fd (i : Fin n) : Finite (D i) := by
    apply Finite.of_surjective (fun p : ∀ i, Q i => p i 0 0)
    intro v
    exact ⟨Pi.single i (Matrix.of fun _ _ => v), by simp⟩
  refine ⟨s, inferInstance, fun i : s => Q i.val, inferInstance, inferInstance, φ, surj,
    fun i => matrix_four_generators _ _, ?_⟩
  obtain ⟨N, hn⟩ := nil_kernel j inj
  have mem (a : R) (hz : φ a = 0) : j a ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.injective
    exact ((ker a).mp hz).trans (map_zero e).symm
  exact ⟨N, fun a ha l hl => hn a (mem a ha) l (fun b hb => mem b (hl b hb))⟩

end MathlibExt.Algebra.FiniteRingFiniteBasis

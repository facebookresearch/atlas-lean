/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.LeftGather
public import MathlibExt.Algebra.SemigroupIdentities.Internal.LocalMonoid
public import MathlibExt.Algebra.SemigroupIdentities.Internal.Permutative

/-!
# Bases of identities for products of local monoids

The product of all local monoids of a semigroup has a basis of identities in few letters if the
semigroup is finite and all these monoids are commutative, or if all of them satisfy
`x y x = x x y` and one of them contains elements `s`, `b` with `s ^ (k + 1) * b ≠ b` for all `k`.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

open Subsemigroup (corner mem_corner_iff)

variable {S : Type} [Semigroup S]

private theorem permLaw_zero (h : ∀ a b : S, a * b = b * a) : PermLaw 0 S := by
  intro z P Q x y hP hQ
  rw [List.length_eq_zero_iff.1 hP, List.length_eq_zero_iff.1 hQ]
  simp [← WithOne.coe_mul, h (z x) (z y)]

-- If all local monoids of a finite semigroup are commutative, then their product has a basis of
-- identities in few letters.
theorem fewLetterBased_localProd_of_comm [Finite S]
    (h : ∀ e a b : S, e * e = e → e * a = a → a * e = a → e * b = b → b * e = b → a * b = b * a) :
    FewLetterBased (LocalProd S) := by
  have h1 : PermLaw 0 (LocalProd S) := permLaw_zero fun a b => funext fun e => by
    obtain ⟨h2, h3⟩ := (mem_corner_iff e.2).1 (a e).2
    obtain ⟨h4, h5⟩ := (mem_corner_iff e.2).1 (b e).2
    exact Subtype.ext (h e.1 (a e).1 (b e).1 e.2 h2 h3 h4 h5)
  exact h1.fewLetterBased

-- A monoid with the law `x y x = x x y` that contains elements `s`, `b` with `s ^ (k + 1) * b ≠ b`
-- for all `k` satisfies `LocalGather True`.
private theorem localGather_of_unit {o : S} (ho : ∀ a : S, o * a = a ∧ a * o = a)
    (hG : ∀ a b : S, a * b * a = a * a * b)
    (hc : ∃ s b : S, ∀ k : ℕ, (s : WithOne S) ^ (k + 1) * b ≠ b) : LocalGather True S := by
  have h1 : ∀ (x : S) (k : ℕ), (o : WithOne S) * (x : WithOne S) ^ (k + 1) =
      (x : WithOne S) ^ (k + 1) := by
    intro x k
    rw [pow_succ', ← mul_assoc, ← WithOne.coe_mul, (ho x).1]
  have h2 : ∀ (x : S) (k : ℕ), (x : WithOne S) ^ (k + 1) * (o : WithOne S) =
      (x : WithOne S) ^ (k + 1) := by
    intro x k
    rw [pow_succ, mul_assoc, ← WithOne.coe_mul, (ho x).2]
  have hoo : o * o = o := (ho o).1
  have hOk : Ok True (1 : WithOne S) := Or.inr trivial
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y b _
    induction y using WithOne.cases_on with
    | one => simp
    | coe y =>
      rw [← WithOne.coe_mul, ← WithOne.coe_mul, hG]
      rfl
  · obtain ⟨s, b, hs⟩ := hc
    refine ⟨o, s, b, hoo, fun k => ?_⟩
    rw [h1, ← WithOne.coe_mul, (ho b).1]
    exact hs k
  · intro k l h a x b _
    have h3 := h o x 1 hOk hoo
    rw [mul_one, mul_one, h1, h1] at h3
    rw [h3]
  · intro k l h a x y b _
    have h3 := h o x y 1 hOk hoo
    rw [mul_one, mul_one, h1, h1] at h3
    rw [mul_assoc (a : WithOne S), h3, ← mul_assoc]
  · intro k l h x c b _
    have h3 := h o x 1 hOk hoo
    rw [mul_one, mul_one, h2, h2] at h3
    rw [h3]
  · intro k l h x y c b _
    have h3 := h o x y 1 hOk hoo
    rw [mul_one, mul_one, mul_assoc, h2, mul_assoc, h2] at h3
    rw [h3]

-- If all local monoids of a semigroup satisfy `x y x = x x y` and one of them contains `s`, `b`
-- with `s ^ (k + 1) * b ≠ b` for all `k`, then their product has a basis of identities in few
-- letters.
theorem fewLetterBased_localProd_of_gather
    (h : ∀ e a b : S, e * e = e → e * a = a → a * e = a → e * b = b → b * e = b →
      a * b * a = a * a * b)
    (hc : ∃ e s b : S, e * e = e ∧ e * s = s ∧ s * e = s ∧ e * b = b ∧ b * e = b ∧
      ∀ k : ℕ, (s : WithOne S) ^ (k + 1) * b ≠ b) : FewLetterBased (LocalProd S) := by
  classical
  have hmem : ∀ (a : LocalProd S) (e : {e : S // e * e = e}),
      e.1 * (a e).1 = (a e).1 ∧ (a e).1 * e.1 = (a e).1 := fun a e =>
    (mem_corner_iff e.2).1 (a e).2
  let o : LocalProd S := fun e => ⟨e.1, (mem_corner_iff e.2).2 ⟨e.2, e.2⟩⟩
  refine (localGather_of_unit (o := o) (fun a => ⟨funext fun e => Subtype.ext (hmem a e).1,
    funext fun e => Subtype.ext (hmem a e).2⟩) (fun a b => funext fun e => Subtype.ext
    (h e.1 (a e).1 (b e).1 e.2 (hmem a e).1 (hmem a e).2 (hmem b e).1 (hmem b e).2))
    ?_).fewLetterBased
  obtain ⟨e, s, b, he, hes, hse, heb, hbe, hs⟩ := hc
  let ι : corner e →ₙ* S := MulMemClass.subtype (corner e)
  let φ : LocalProd S →ₙ* S :=
    ι.comp (Pi.evalMulHom (fun e : {e : S // e * e = e} => corner e.1) ⟨e, he⟩)
  let s' : LocalProd S := Function.update o ⟨e, he⟩ ⟨s, (mem_corner_iff he).2 ⟨hes, hse⟩⟩
  let b' : LocalProd S := Function.update o ⟨e, he⟩ ⟨b, (mem_corner_iff he).2 ⟨heb, hbe⟩⟩
  have hs' : φ s' = s :=
    congrArg ι (Function.update_self (⟨e, he⟩ : {e : S // e * e = e}) _ o)
  have hb' : φ b' = b :=
    congrArg ι (Function.update_self (⟨e, he⟩ : {e : S // e * e = e}) _ o)
  refine ⟨s', b', fun k hk => hs k ?_⟩
  have := congrArg (WithOne.mapMulHom φ) hk
  rwa [map_mul, map_pow, WithOne.mapMulHom_coe, WithOne.mapMulHom_coe, hs', hb'] at this

end MathlibExt.Algebra.SemigroupIdentities.Internal

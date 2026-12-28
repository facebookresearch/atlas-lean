/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.FiniteRingFiniteBasis.CriticalReduction

import MathlibExt.Algebra.FiniteRingFiniteBasis.HigherDegree
import MathlibExt.Algebra.FiniteRingFiniteBasis.IdealGenerators
import MathlibExt.Algebra.FiniteRingFiniteBasis.QuotientFactors
import MathlibExt.Algebra.FiniteRingFiniteBasis.SemisimpleQuotient
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Generator rank of critical rings under a finite-ring identity

A nilpotent kernel of class at most $c$ requires fewer than $c$ generators beyond lifts from
the quotient. When the quotient is semisimple, there are fewer than $2c$ factors and four
generators per factor suffice. The resulting bound is independent of the critical ring.
-/

namespace MathlibExt.Algebra.FiniteRingFiniteBasis

open MathlibExt.Algebra.VarietyIdentitiesShared

private theorem lift_generators {R ι : Type} [NonUnitalRing R] [Fintype ι]
    (Q : ι → Type) [∀ i, Ring (Q i)] (φ : R →ₙ+* (∀ i, Q i)) (surj : Function.Surjective φ)
    (gens : ∀ i, ∃ s : Finset (Q i), s.card ≤ 4 ∧ NonUnitalSubring.closure (s : Set (Q i)) = ⊤) :
    ∃ E : Finset R, E.card ≤ Fintype.card ι * 4 ∧
      NonUnitalSubring.closure ((E : Set R) ∪ TwoSidedIdeal.ker φ) = ⊤ := by
  classical
  choose G size top using gens
  let lift (i : ι) (a : Q i) := Function.surjInv surj (Pi.single i a)
  have hl (i : ι) (a : Q i) : φ (lift i a) = Pi.single i a := Function.rightInverse_surjInv surj _
  let E : Finset R := Finset.univ.biUnion fun i => (G i).image (lift i)
  let H := NonUnitalSubring.closure ((E : Set R) ∪ TwoSidedIdeal.ker φ)
  have hcard : E.card ≤ Fintype.card ι * 4 := calc
    E.card ≤ ∑ i, ((G i).image (lift i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : ι, 4 := Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (size i)
    _ = _ := by simp
  refine ⟨E, hcard, top_unique fun a _ => ?_⟩
  have axis (i : ι) (v : Q i) : Pi.single i v ∈ H.map φ := by
    let inc : Q i →ₙ+* (∀ j, Q j) :=
      { toFun := Pi.single i, map_zero' := by simp,
        map_add' := fun a b => by
          ext u
          by_cases h : u = i
          · subst u; simp
          · simp [Pi.single_eq_of_ne h]
        map_mul' := fun a b => by
          ext u
          by_cases h : u = i
          · subst u; simp
          · simp [Pi.single_eq_of_ne h] }
    have incl : NonUnitalSubring.closure (G i : Set (Q i)) ≤ (H.map φ).comap inc := by
      apply NonUnitalSubring.closure_le.mpr
      intro u hu
      refine ⟨lift i u, NonUnitalSubring.subset_closure (Or.inl ?_), hl i u⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hu⟩
    rw [top] at incl
    exact incl (show v ∈ (⊤ : NonUnitalSubring (Q i)) from trivial)
  have mem : φ a ∈ H.map φ := by
    have he : (∑ i, Pi.single i (φ a i)) = φ a := by ext j; simp [Finset.sum_apply]
    exact he ▸ (H.map φ).sum_mem (fun i _ => axis i (φ a i))
  obtain ⟨b, hb, eq⟩ := mem
  have ker : a - b ∈ TwoSidedIdeal.ker φ := by rw [TwoSidedIdeal.mem_ker, map_sub, eq, sub_self]
  have hdiff : a - b ∈ H := NonUnitalSubring.subset_closure (Or.inr ker)
  simpa only [sub_add_cancel] using H.add_mem hdiff hb

private theorem fold_map {R C : Type} [NonUnitalRing R] [NonUnitalRing C] (f : R →ₙ+* C)
    (l : List R) (a : R) : f (l.foldl (· * ·) a) = (l.map f).foldl (· * ·) (f a) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [List.foldl_cons, List.map_cons, ih, map_mul]

private theorem strengthen {R C : Type} [NonUnitalRing R] [NonUnitalRing C] (φ : R →ₙ+* C) (e : ℕ)
    (hnil : ∃ N : ℕ, ∀ a, φ a = 0 → ∀ l : List R, (∀ b ∈ l, φ b = 0) →
      N ≤ l.length + 1 → l.foldl (· * ·) a = 0)
    (law : ∀ H : NonUnitalSubring R,
      (∃ n : ℕ, ∀ (a : H) (l : List H), n ≤ l.length → l.foldl (· * ·) a = 0) →
        ∀ (a : H) (l : List H), e ≤ l.length + 1 → l.foldl (· * ·) a = 0) :
    ∀ a, φ a = 0 → ∀ l : List R, (∀ b ∈ l, φ b = 0) → e ≤ l.length + 1 → l.foldl (· * ·) a = 0 := by
  let H := (⊥ : NonUnitalSubring C).comap φ
  let p := NonUnitalSubringClass.subtype H
  obtain ⟨N, init⟩ := hnil
  have old (v : H) (s : List H) (hs : N ≤ s.length) : s.foldl (· * ·) v = 0 := by
    apply NonUnitalSubringClass.subtype_injective H
    rw [fold_map p, map_zero]
    apply init _ (NonUnitalSubring.mem_bot.mp v.prop) _ _ (by simp; omega)
    intro b hb
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hb
    exact NonUnitalSubring.mem_bot.mp w.prop
  intro a ha l hl bound
  let v : H := ⟨a, NonUnitalSubring.mem_bot.mpr ha⟩
  let s : List H := l.attach.map fun b => ⟨b.val, NonUnitalSubring.mem_bot.mpr (hl b.val b.prop)⟩
  have hs : s.map p = l := by simp [s, p, Function.comp_def]
  have hv := law H ⟨N, old⟩ v s (by simpa [s] using bound)
  have he := (fold_map p s v).symm.trans ((congrArg p hv).trans (map_zero p))
  rw [hs] at he
  exact he

private theorem tuple_of_finset {R : Type} [NonUnitalRing R] (T : Finset R) (n : ℕ)
    (hl : T.card ≤ n) (top : NonUnitalSubring.closure (T : Set R) = ⊤) :
    ∃ y : Fin n → R, Function.Surjective (MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift y)) := by
  classical
  let j := T.equivFin.toEmbedding.trans (Fin.castLEEmb hl)
  let y := Function.extend j (fun i : T => i.val) (fun _ => 0)
  let v := MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift y)
  let h : MonoidAlgebra ℤ (FreeSemigroup (Fin n)) →ₙ+* R := v
  have incl : NonUnitalSubring.closure (T : Set R) ≤ h.range := by
    apply NonUnitalSubring.closure_le.mpr
    intro a ha
    let i := j ⟨a, ha⟩
    refine ⟨MonoidAlgebra.ofMagma ℤ _ (FreeSemigroup.of i), ?_⟩
    apply (DFunLike.congr_fun ((MonoidAlgebra.liftMagma ℤ).symm_apply_apply (FreeSemigroup.lift y))
      (FreeSemigroup.of i)).trans
    exact j.injective.extend_apply (fun b : T => b.val) (fun _ => (0 : R)) ⟨a, ha⟩
  rw [top] at incl
  exact ⟨y, fun a => incl (show a ∈ (⊤ : NonUnitalSubring R) from trivial)⟩

/-- **One identity bounds the generator rank of finite critical models.** Every finite associative
ring $A$ satisfies a polynomial identity such that any finite critical associative ring satisfying
it is generated by at most $9|A|$ elements, with no multiplicative unit required. Criticality
means failing an identity valid on every strictly smaller section, a section being a homomorphic
image of a subring. The bound is not asserted to be sharp.

Source: [A. A. Iskander, *The radical in ring varieties* (§2, Lemma 5)][iskander1977radical]
for the degree-raising identity. -/
public theorem exists_identity_bounding_critical_rank (A : Type) [NonUnitalRing A] [Finite A] :
    ∃ q : RingWord, IsRingIdentity A q ∧ ∀ (R : Type) [NonUnitalRing R] [Finite R],
      IsRingIdentity R q → IsIdentityCritical R → ∃ y : Fin (9 * Nat.card A) → R,
        Function.Surjective (MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift y)) := by
  classical
  obtain ⟨q, hq, law⟩ := exists_identity_bounding_nilpotent_subrings A
  refine ⟨q, hq, ?_⟩
  intro R instR finR ok crit
  obtain ⟨ι, instI, Q, instQ, nontriv, φ, surj, gens, init⟩ := exists_nilpotent_kernel_product R
  have nil := strengthen φ (Nat.card A) init (law R ok)
  have cf := card_factors_lt_twice R ι crit Q φ surj _ Nat.card_pos nil
  obtain ⟨E, hE, hg⟩ := lift_generators Q φ surj gens
  obtain ⟨T, hT, _, hG⟩ := exists_few_ideal_generators R crit (TwoSidedIdeal.ker φ) _ Nat.card_pos
    (fun a ha l hl => nil a ((TwoSidedIdeal.mem_ker φ).mp ha) l fun b hb =>
      (TwoSidedIdeal.mem_ker φ).mp (hl b hb)) E hg
  apply tuple_of_finset (E ∪ T) _ _ (by simpa only [Finset.coe_union] using hG)
  have h := Finset.card_union_le E T
  omega

end MathlibExt.Algebra.FiniteRingFiniteBasis

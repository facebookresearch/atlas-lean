/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Tactic

/-!
# A totally real quaternion extension of the rationals

## References

* J. S. Milne, *Fields and Galois Theory*, Exercise 3-3, with solution.
-/
namespace QuadraticAlgebra
open Module IntermediateField
private abbrev A :=
  QuadraticAlgebra ℚ 2 0

private abbrev B :=
  QuadraticAlgebra A 3 0

private abbrev s : A :=
  omega

private abbrev S : B :=
  QuadraticAlgebra.C s

private abbrev t : B :=
  omega

private abbrev D :=
  (2 + S) * (3 + t)

private abbrev E :=
  QuadraticAlgebra B D 0

private abbrev S' : E :=
  QuadraticAlgebra.C S

private abbrev T' : E :=
  QuadraticAlgebra.C t

private abbrev U : E :=
  omega

private abbrev k : B :=
  S - 1

private abbrev l : B :=
  (QuadraticAlgebra.C (⟨0, 1 / 2⟩ : A)) * (t - 1)

private def ev {R W : Type*} [CommRing R] [CommRing W] {d : R} (f : R →+* W) (u : W)
    (h : u ^ 2 = f d) : QuadraticAlgebra R d 0 →+* W
    where
  toFun v := f v.re + f v.im * u
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp; ring
  map_mul' a b := by simp [re_mul, im_mul]; linear_combination -(f a.im * f b.im) * h

private lemma extQ {R W : Type*} [CommRing R] [CommRing W] {d : R}
    (f g : QuadraticAlgebra R d 0 →+* W)
    (c : f.comp (algebraMap R _) = g.comp (algebraMap R _)) (o : f omega = g omega) :
    f = g := by
  ext1 x
  have v : x = QuadraticAlgebra.C x.re + QuadraticAlgebra.C x.im * omega := by
    ext <;> simp [omega, re_mul, im_mul]
  have hc (z : R) : f (QuadraticAlgebra.C z) = g (QuadraticAlgebra.C z) :=
    DFunLike.congr_fun c z
  rw [v, map_add, map_add, map_mul, map_mul, hc, hc, o]

private def ea : A →+* A :=
  ev (algebraMap ℚ A) (-s) (by decide +kernel)

private def sb : B →+* B :=
  ev ((algebraMap A B).comp ea) t (by decide +kernel)

private def tb : B →+* B :=
  ev (algebraMap A B) (-t) (by decide +kernel)

private def first : E →+* E :=
  ev ((algebraMap B E).comp sb) (QuadraticAlgebra.C k * U) (by decide +kernel)

private def second : E →+* E :=
  ev ((algebraMap B E).comp tb) (QuadraticAlgebra.C l * U) (by decide +kernel)

private lemma extB {W : Type*} [CommRing W] (f g : B →+* W) (hs : f S = g S)
    (ht : f t = g t) : f = g :=
  extQ f g (extQ _ _ (RingHom.ext_rat ..) hs) ht

private lemma extE {W : Type*} [CommRing W] (f g : E →+* W) (hs : f S' = g S')
    (ht : f T' = g T') (hu : f U = g U) : f = g :=
  extQ f g (extB _ _ hs ht) hu

private instance twoNonsquareRational : Fact (∀ x : ℚ, x ^ 2 ≠ 2 + 0 * x) :=
  ⟨fun x h => by
    have H : IsSquare (2 : ℚ) := ⟨x, by linear_combination -h⟩
    norm_num at H⟩

private instance threeNonsquareSqrtTwo : Fact (∀ x : A, x ^ 2 ≠ 3 + 0 * x) :=
  ⟨by
    intro x h; obtain ⟨a, b⟩ := x; rw [zero_mul, add_zero, pow_two] at h
    have ha := congrArg re h; have hb := congrArg im h
    change a * a + 2 * b * b = 3 at ha; change a * b + b * a + 0 * b * b = 0 at hb
    have eq : a * b = 0 := by linarith
    rcases mul_eq_zero.mp eq with e | e
    · subst a; have H : IsSquare (3 / 2 : ℚ) := ⟨b, by linear_combination -ha / 2⟩
      norm_num at H
    · subst b; have H : IsSquare (3 : ℚ) := ⟨a, by linear_combination -ha⟩; norm_num at H⟩

private instance quaternionRadicandNonsquare : Fact (∀ x : B, x ^ 2 ≠ D + 0 * x) :=
  ⟨by
    intro x h; rw [zero_mul, add_zero] at h
    have n : x ≠ 0 := by rintro rfl; exact (by decide +kernel : (0 : B) ^ 2 ≠ D) h
    have st : sb (sb x) = x :=
      DFunLike.congr_fun
        (extB (sb.comp sb) (RingHom.id B) (by decide +kernel) (by decide +kernel)) x
    have h2 : (sb x) ^ 2 = (k * x) ^ 2 := by rw [mul_pow, ← map_pow, h]; decide +kernel
    have twist : sb k * k = -1 := by decide +kernel
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with e | e
    · have hh := congrArg sb e
      rw [st, map_mul, e, ← mul_assoc, twist, neg_one_mul] at hh
      exact (neg_ne_self.mpr n) hh.symm
    · have hh := congrArg sb e
      rw [st, map_neg, map_mul, e, mul_neg, neg_neg, ← mul_assoc, twist,
        neg_one_mul] at hh
      exact (neg_ne_self.mpr n) hh.symm⟩

private abbrev H :=
  QuaternionGroup 2

private def rot : ZMod 4 → E →+* E := fun i =>
  match i.val with
  | 0 => RingHom.id E
  | 1 => first
  | 2 => first.comp first
  | _ => first.comp (first.comp first)

private def act : H → E →+* E
  | .a i => rot i
  | .xa i => second.comp (rot i)

private def triple (f : E →+* E) :=
  (f S', f T', f U)

private lemma extTr (f g : E →+* E) (e : triple f = triple g) : f = g :=
  extE _ _ (congrArg Prod.fst e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)

private lemma actOne : act 1 = RingHom.id E := by rfl

set_option maxHeartbeats 1800000 in
-- The finite table checks all products on three explicit quadratic-tower generators.
-- The finite multiplication checks reduce nested quadratic-algebra coordinates over ℚ.

private lemma testMul (i j : H) : triple (act (i * j)) = triple ((act i).comp (act j)) := by
  revert j
  cases i with
  | a i => fin_cases i <;> decide +kernel
  | xa i => fin_cases i <;> decide +kernel

private lemma actMul (i j : H) : act (i * j) = (act i).comp (act j) :=
  extTr _ _ (testMul i j)

private lemma actInj : Function.Injective (fun i => triple (act i)) := by
  unfold Function.Injective; decide +kernel

private def auto (g : H) : E ≃ₐ[ℚ] E :=
  RingEquiv.toRatAlgEquiv
    (RingEquiv.ofRingHom (act g) (act g⁻¹) (by rw [← actMul, mul_inv_cancel, actOne])
      (by rw [← actMul, inv_mul_cancel, actOne]))

private def hom : H →* (E ≃ₐ[ℚ] E) where
  toFun := auto
  map_one' := by apply AlgEquiv.ext; intro z; exact DFunLike.congr_fun actOne z
  map_mul' i j := by apply AlgEquiv.ext; intro z; exact DFunLike.congr_fun (actMul i j) z

private lemma dimension : finrank ℚ E = 8 := by
  rw [← Module.finrank_mul_finrank ℚ B E, ← Module.finrank_mul_finrank ℚ A B,
    finrank_eq_two, finrank_eq_two, finrank_eq_two]

private lemma iso : ∃ e : H ≃* (E ≃ₐ[ℚ] E), ∀ g w, e g w = act g w := by
  let := FiniteDimensional.of_finrank_pos (K := ℚ) (V := E) (by rw [dimension]; decide)
  have inj : Function.Injective hom := fun i j eq =>
    actInj
      (Prod.ext (DFunLike.congr_fun eq S')
        (Prod.ext (DFunLike.congr_fun eq T') (DFunLike.congr_fun eq U)))
  have low := Fintype.card_le_of_injective hom inj
  have up := AlgEquiv.card_le (F := ℚ) (K := E)
  rw [dimension] at up; have card : Fintype.card H = 8 := QuaternionGroup.card
  exact
    ⟨MulEquiv.ofBijective hom
        ((Fintype.bijective_iff_injective_and_card hom).mpr ⟨inj, by omega⟩),
      fun _ _ => rfl⟩

private noncomputable abbrev sr :=
  Real.sqrt 2

private noncomputable abbrev tr :=
  Real.sqrt 3

private noncomputable abbrev ur :=
  Real.sqrt ((2 + sr) * (3 + tr))

private noncomputable def aReal : A →+* ℝ :=
  ev (Rat.castHom ℝ) sr (by exact Real.sq_sqrt (by norm_num))

private noncomputable def bReal : B →+* ℝ :=
  ev aReal tr (by rw [map_ofNat]; exact Real.sq_sqrt (by norm_num))

private lemma embS : bReal S = sr := by
  change aReal s + aReal 0 * tr = sr; rw [map_zero, zero_mul, add_zero]
  change (Rat.castHom ℝ) 0 + (Rat.castHom ℝ) 1 * sr = sr
  rw [map_zero, map_one, one_mul, zero_add]

private lemma embT : bReal t = tr := by simp [bReal, t, ev, omega]

private noncomputable def cReal : E →+* ℝ :=
  ev bReal ur
    (by
      rw [show D = (2 + S) * (3 + t) from rfl, map_mul, map_add, map_add, map_ofNat,
        map_ofNat, embS, embT]
      exact Real.sq_sqrt (by dsimp only [sr, tr]; positivity))

private lemma realVals : cReal S' = sr ∧ cReal T' = tr ∧ cReal U = ur := by
  change
    bReal S + bReal 0 * ur = sr ∧
      bReal t + bReal 0 * ur = tr ∧ bReal 0 + bReal 1 * ur = ur
  rw [embS, embT, map_zero, map_one]; simp

private noncomputable abbrev L :=
  adjoin ℚ ({ sr, tr, ur } : Set ℝ)

private lemma inField (z : E) : cReal z ∈ L := by
  have h1 : sr ∈ L := subset_adjoin ℚ _ (by simp)
  have h2 : tr ∈ L := subset_adjoin ℚ _ (by simp)
  have h3 : ur ∈ L := subset_adjoin ℚ _ (by simp)
  have hA (a : A) : aReal a ∈ L :=
    L.add_mem (L.algebraMap_mem _) (L.mul_mem (L.algebraMap_mem _) h1)
  have hB (b : B) : bReal b ∈ L := L.add_mem (hA _) (L.mul_mem (hA _) h2)
  exact L.add_mem (hB _) (L.mul_mem (hB _) h3)

private lemma realEquiv : ∃ e : E ≃ₐ[ℚ] L, ∀ z, (e z : ℝ) = cReal z := by
  let φ := cReal.toRatAlgHom
  have h : L ≤ φ.fieldRange := by
    apply adjoin_le_iff.mpr; intro z hz; rcases hz with h | h | h
    · exact ⟨S', realVals.1.trans h.symm⟩
    · exact ⟨T', realVals.2.1.trans h.symm⟩
    · exact ⟨U, realVals.2.2.trans (Set.mem_singleton_iff.mp h).symm⟩
  let ψ : E →ₐ[ℚ] L := φ.codRestrict L.toSubalgebra inField
  refine ⟨AlgEquiv.ofBijective ψ ⟨ψ.injective, ?_⟩, fun _ => rfl⟩
  intro z; obtain ⟨w, hw⟩ := h z.prop; exact ⟨w, Subtype.ext hw⟩

/-- **A real quadratic tower over ℚ realizes the quaternion group of order eight.**
For s=√2, t=√3 and u=√((2+s)(3+t)), let M=ℚ(s,t) and K=M(u)=ℚ(s,t,u). Then M has degree 4 and
K degree 8 over ℚ, K/ℚ is Galois, and there is an isomorphism from the quaternion group Q₈ to
Gal(K/ℚ) taking the standard generators a and x respectively to the noncommuting lifts
σ : (s,t,u) ↦ (−s,t,(s−1)u) and τ : (s,t,u) ↦ (s,−t,s(t−1)u/2). Both lifts have order four,
with common square fixing s,t and negating u.

Source: posed as an exercise in J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10, Exercise 3-3, p. 46, with Milne's solution on pp. 133–134. The explicit isomorphism with the quaternion group and its multiplication table are derived here.
-/
public theorem real_biquadratic_quaternion_radical_extension :
    let s := Real.sqrt 2
    let t := Real.sqrt 3
    let u := Real.sqrt ((2 + s) * (3 + t))
    let K := adjoin ℚ ({ s, t, u } : Set ℝ)
    let M := adjoin ℚ ({ s, t } : Set ℝ)
    let x : K := ⟨s, subset_adjoin _ _ (by simp)⟩
    let y : K := ⟨t, subset_adjoin _ _ (by simp)⟩
    let z : K := ⟨u, subset_adjoin _ _ (by simp)⟩
    finrank ℚ M = 4 ∧
      finrank ℚ K = 8 ∧
        IsGalois ℚ K ∧
          ∃ φ : QuaternionGroup 2 ≃* (K ≃ₐ[ℚ] K),
            let σ := φ (.a 1)
            let τ := φ (.xa 0)
            σ x = -x ∧
              σ y = y ∧
                σ z = (x - 1) * z ∧
                  τ x = x ∧
                    τ y = -y ∧
                      τ z = x * (y - 1) / 2 * z ∧
                        σ ^ 2 = τ ^ 2 ∧
                          (σ ^ 2) z = -z ∧
                            orderOf σ = 4 ∧ orderOf τ = 4 ∧ σ * τ ≠ τ * σ := by
  intro a b c K M x y z
  obtain ⟨e, vals⟩ := realEquiv; obtain ⟨q, hq⟩ := iso
  let φ := q.trans e.autCongr
  have d : finrank ℚ K = 8 := e.toLinearEquiv.finrank_eq.symm.trans dimension
  let fin := FiniteDimensional.of_finrank_pos (K := ℚ) (V := K) (by rw [d]; decide)
  have dc : Nat.card (K ≃ₐ[ℚ] K) = 8 :=
    (Nat.card_congr φ.toEquiv.symm).trans
      (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card])
  have hxy : e S' = x ∧ e T' = y ∧ e U = z :=
    ⟨Subtype.ext ((vals _).trans realVals.1), Subtype.ext ((vals _).trans realVals.2.1),
      Subtype.ext ((vals _).trans realVals.2.2)⟩
  have dm : finrank ℚ M = 4 := by
    let f := bReal.toRatAlgHom
    have eq : M = f.fieldRange := by
      refine le_antisymm (adjoin_le_iff.mpr ?_) ?_
      · rintro w (h | h)
        exacts [⟨S, embS.trans h.symm⟩, ⟨t, embT.trans (Set.mem_singleton_iff.mp h).symm⟩]
      · rintro w ⟨v, rfl⟩; have ha : sr ∈ M := mem_adjoin_pair_left ℚ a b
        have hb : tr ∈ M := mem_adjoin_pair_right ℚ a b
        have hA (v : A) : aReal v ∈ M :=
          M.add_mem (M.algebraMap_mem _) (M.mul_mem (M.algebraMap_mem _) ha)
        exact M.add_mem (hA _) (M.mul_mem (hA _) hb)
    rw [eq]; change finrank ℚ f.range = _
    rw [← (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq, ←
      Module.finrank_mul_finrank ℚ A B, finrank_eq_two, finrank_eq_two]
  refine ⟨dm, d, IsGalois.of_card_aut_eq_finrank _ _ (dc.trans d.symm), φ, ?_⟩
  have action (g : H) (w : E) : φ g (e w) = e (act g w) := by
    change e (q g (e.symm (e w))) = _; rw [e.symm_apply_apply, hq]
  have calc1 : act (.a 1) S' = -S' ∧ act (.a 1) T' = T' ∧ act (.a 1) U = (S' - 1) * U :=
    by decide +kernel
  have calc2 :
    act (.xa 0) S' = S' ∧ act (.xa 0) T' = -T' ∧ 2 * act (.xa 0) U = S' * (T' - 1) * U :=
    by decide +kernel
  have prod : (.a 1 : H) ^ 2 = (.xa 0) ^ 2 := by decide
  dsimp only
  rw [← hxy.1, ← hxy.2.1, ← hxy.2.2, action, action, action, action, action, action,
    calc1.1, calc1.2.1, calc1.2.2, calc2.1, calc2.2.1, map_neg, map_mul, map_sub, map_one]
  refine
    ⟨rfl, rfl, rfl, rfl, map_neg _ _, ?_, by rw [← map_pow, ← map_pow, prod], ?_, ?_, ?_,
      ?_⟩
  · have h := congrArg e calc2.2.2; simp only [map_mul, map_ofNat, map_sub, map_one] at h
    linear_combination h / 2
  · rw [← map_pow, action, show act ((.a 1 : H) ^ 2) U = -U by decide +kernel, map_neg]
  · rw [φ.orderOf_eq, QuaternionGroup.orderOf_a_one]
  · rw [φ.orderOf_eq, QuaternionGroup.orderOf_xa]
  · rw [← map_mul, ← map_mul]
    exact fun h => (by decide : (.a 1 : H) * (.xa 0) ≠ (.xa 0) * (.a 1)) (φ.injective h)


end QuadraticAlgebra

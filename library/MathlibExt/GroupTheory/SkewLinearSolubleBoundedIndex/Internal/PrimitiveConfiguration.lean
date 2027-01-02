/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.PGroup
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.FiniteLength
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.LinearPGroups

/-!
# From a hyperelementary group to a primitive one

Let `E` be a division algebra over a field `Z` of characteristic zero, `n ≠ 0`, and `ρ` a
homomorphism from a finite group `G` to the invertible `n × n` matrices over `E` whose image spans
`M_n(E)` over `Z`. Let `p` be a prime and `C` a commutative normal subgroup of `G` such that every
element of `G` has a power with exponent a power of `p` in `C`. Then there are a finite group `H` of
invertible `l × l` matrices over `E`, `1 ≤ l ≤ n`, that spans `M_l(E)` over `Z`, and a normal
subgroup `A` of `H` that contains its centralizer and spans a field over `Z`, such that `H ⧸ A` is a
`p`-group (`exists_primitive_configuration`).

Replace `G` by its image and let `A` be a normal abelian subgroup that contains `C` and its own
centralizer. The algebra spanned by `A` is a product of fields. If it is not a field, one of its
idempotents `e ≠ 0, 1` is equal or orthogonal to each of its conjugates, and the compressions
`e g e` of the group elements `g` that fix `e` by conjugation span the smaller matrix algebra cut
out by `e`. Induction on `n` ends the proof.
-/

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

section Idempotents

open Matrix Module

variable {E : Type} [DivisionRing E] {n : ℕ}

private theorem split_projection (e : Matrix (Fin n) (Fin n) E) (hne : e ≠ 0)
    (he : e * e = e) :
    ∃ l : ℕ, 0 < l ∧ l ≤ n ∧ ∃ (P : Matrix (Fin l) (Fin n) E) (Q : Matrix (Fin n) (Fin l) E),
      P * Q = 1 ∧ Q * P = e := by
  let f := Matrix.toLinearMapRight' e
  have hff : f.comp f = f := by rw [← Matrix.toLinearMapRight'_mul, he]
  let W := LinearMap.range f
  let l := finrank E W
  let b : W ≃ₗ[E] (Fin l → E) := (Module.finBasis E W).equivFun
  let p := W.subtype.comp b.symm.toLinearMap
  let q := b.toLinearMap.comp f.rangeRestrict
  refine ⟨l, ?_, ?_, p.toMatrixRight', q.toMatrixRight', ?_, ?_⟩
  · apply finrank_pos_iff.mpr
    apply Submodule.nontrivial_iff_ne_bot.mpr
    intro hz
    have := LinearMap.range_eq_bot.mp hz
    exact hne (Matrix.toLinearMapRight'.injective (this.trans (map_zero _).symm))
  · simpa using f.finrank_range_le
  · have hfix (x : W) : f.rangeRestrict x.val = x := by
      apply Subtype.ext
      change f x.val = x.val
      obtain ⟨y, hy⟩ := x.property
      rw [← hy]
      exact LinearMap.congr_fun hff y
    have hid : q.comp p = LinearMap.id := by
      apply LinearMap.ext
      intro x
      change b (f.rangeRestrict (b.symm x).val) = x
      rw [hfix, LinearEquiv.apply_symm_apply]
    rw [← LinearMap.toMatrixRight'_comp, hid, LinearMap.toMatrixRight'_id]
  · have hprod : p.comp q = f := by
      apply LinearMap.ext
      intro x
      change (b.symm (b (f.rangeRestrict x))).val = f x
      rw [LinearEquiv.symm_apply_apply]
      rfl
    rw [← LinearMap.toMatrixRight'_comp, hprod]
    exact LinearEquiv.apply_symm_apply _ _

private theorem supported_idempotent {R : Type} [CommRing R] [IsSemisimpleRing R]
    (I : MaximalSpectrum R) : ∃ e : R, e ≠ 0 ∧ e - 1 ∈ I.asIdeal ∧
      ∀ a ∈ I.asIdeal, e * a = 0 := by
  classical
  let d (J : MaximalSpectrum R) : R ⧸ J.asIdeal := if J = I then 1 else 0
  obtain ⟨e, he⟩ := (IsArtinianRing.equivPi R).surjective d
  have h (J : MaximalSpectrum R) : Ideal.Quotient.mk J.asIdeal e = d J := congrFun he J
  have he1 : Ideal.Quotient.mk I.asIdeal e = 1 := by simp [h, d]
  refine ⟨e, fun hz => by simp [hz] at he1,
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, he1, map_one, sub_self]), ?_⟩
  intro a ha
  apply (IsArtinianRing.equivPi R).injective
  funext J
  rw [IsArtinianRing.equivPi_apply, map_mul, h, IsArtinianRing.equivPi_apply, map_zero]
  by_cases hJI : J = I
  · subst J; rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, mul_zero]
  simp [d, hJI]

-- A commutative semisimple ring that is not a field has a nontrivial idempotent `e` such that every
-- idempotent `x` has `e * x = e` or `e * x = 0`.
private theorem exists_proper_idempotent (R : Type) [CommRing R] [Nontrivial R]
    [IsSemisimpleRing R] (h : ¬ IsField R) :
    ∃ e : R, e ≠ 0 ∧ e ≠ 1 ∧ e * e = e ∧ ∀ x : R, x * x = x → e * x = e ∨ e * x = 0 := by
  obtain ⟨I, hi⟩ := (inferInstance : Nonempty (MaximalSpectrum R)).some
  let J : MaximalSpectrum R := ⟨I, hi⟩
  obtain ⟨e, he0, he1, he⟩ := supported_idempotent J
  have hkeep (a : R) (ha : a - 1 ∈ I) : e * a = e := by
    have ht := he _ ha
    rwa [mul_sub, mul_one, sub_eq_zero] at ht
  refine ⟨e, he0, ?_, hkeep e he1, ?_⟩
  · intro heq
    apply Ring.ne_bot_of_isMaximal_of_not_isField hi h
    exact eq_bot_iff.mpr fun a ha => Ideal.mem_bot.mpr (by simpa [heq] using he a ha)
  · intro x hx
    have hm : x * (x - 1) ∈ I := by rw [mul_sub, hx, mul_one, sub_self]; exact I.zero_mem
    exact ((hi.isPrime.mem_or_mem hm).imp (he x) (hkeep x)).symm

-- An idempotent matrix other than `0` and `1` factors through a smaller size.
private theorem strict_projection_factor (e : Matrix (Fin n) (Fin n) E) (he0 : e ≠ 0)
    (he1 : e ≠ 1) (he : e * e = e) :
    ∃ l : ℕ, 0 < l ∧ l < n ∧ ∃ (P : Matrix (Fin l) (Fin n) E) (Q : Matrix (Fin n) (Fin l) E),
      P * Q = 1 ∧ Q * P = e := by
  obtain ⟨l, hl, hln, P, Q, hPQ, hQP⟩ := split_projection e he0 he
  refine ⟨l, hl, hln.lt_of_ne ?_, P, Q, hPQ, hQP⟩
  rintro rfl
  exact he1 (hQP.symm.trans (mul_eq_one_comm.mp hPQ))

end Idempotents

section Compression

variable {Z E G : Type} [Field Z] [DivisionRing E] [Algebra Z E] [Group G] [Finite G]
  {n : ℕ}

private theorem compress_span (ρ : G →* (Matrix (Fin n) (Fin n) E)ˣ)
    (hs : ∀ W : Submodule Z (Matrix (Fin n) (Fin n) E), (∀ g, (ρ g).val ∈ W) → ∀ x, x ∈ W)
    (e : Matrix (Fin n) (Fin n) E) (he0 : e ≠ 0) (he1 : e ≠ 1) (he : e * e = e)
    (hor : ∀ g, e * (ρ g).val * e = e * (ρ g).val ∨ e * (ρ g).val * e = 0) :
    ∃ (l : ℕ) (_ : NeZero l) (S : Subgroup G) (π : S →* (Matrix (Fin l) (Fin l) E)ˣ),
      l < n ∧ ∀ W : Submodule Z (Matrix (Fin l) (Fin l) E),
        (∀ g, (π g).val ∈ W) → ∀ x, x ∈ W := by
  obtain ⟨l, hl, hln, P, Q, hPQ, hQP⟩ := strict_projection_factor e he0 he1 he
  let T : Submonoid G :=
    { carrier := {g | e * (ρ g).val * e = e * (ρ g).val}
      one_mem' := by simp [he]
      mul_mem' := by
        intro a b ha hb
        change e * (ρ a).val * e = e * (ρ a).val at ha
        change e * (ρ b).val * e = e * (ρ b).val at hb
        change e * (ρ (a * b)).val * e = e * (ρ (a * b)).val
        rw [map_mul, Units.val_mul, ← mul_assoc, ← ha, mul_assoc (e * _),
          mul_assoc (e * _), hb] }
  let S : Subgroup G :=
    { T with
      inv_mem' := by
        intro g hg
        have hi : g⁻¹ = g ^ (orderOf g - 1) := by
          apply mul_right_cancel (b := g)
          rw [inv_mul_cancel, pow_sub_one_mul (orderOf_pos g).ne', pow_orderOf_eq_one]
        rw [hi]
        exact T.pow_mem hg _ }
  have hPe : P * e = P := by rw [← hQP, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have heQ : e * Q = Q := by rw [← hQP, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  let F : Matrix (Fin n) (Fin n) E →ₗ[Z] Matrix (Fin l) (Fin l) E :=
    { toFun := fun x => P * x * Q
      map_add' := fun x y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hproj (x : Matrix (Fin n) (Fin n) E) : F (e * x * e) = F x := by
    change P * (e * x * e) * Q = P * x * Q
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPe, Matrix.mul_assoc, heQ]
  let π : S →* Matrix (Fin l) (Fin l) E :=
    { toFun := fun g => F (ρ g).val
      map_one' := by simp [F, hPQ]
      map_mul' := by
        intro a b
        have ha : e * (ρ a).val * e = e * (ρ a).val := a.property
        have hpa : P * (ρ a).val * e = P * (ρ a).val := by
          simpa only [← Matrix.mul_assoc, hPe] using congrArg (P * ·) ha
        change P * (ρ (a.val * b.val)).val * Q = P * (ρ a).val * Q * (P * (ρ b).val * Q)
        rw [map_mul, Units.val_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, Matrix.mul_assoc (P * (ρ a).val) Q P, hQP, hpa] }
  refine ⟨l, ⟨hl.ne'⟩, S, π.toHomUnits, hln, ?_⟩
  intro W hW x
  have hsur : F (Q * x * P) = x := by
    change P * (Q * x * P) * Q = x
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul,
      Matrix.mul_assoc, hPQ, Matrix.mul_one]
  rw [← hsur]
  apply hs (W.comap F) _ (Q * x * P)
  intro g
  change F (ρ g).val ∈ W
  rcases hor g with hg | hg
  · exact hW ⟨g, hg⟩
  rw [← hproj, hg, map_zero]
  exact W.zero_mem

private theorem abelian_span [CharZero Z]
    (ρ : G →* (Matrix (Fin n) (Fin n) E)ˣ) (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] :
    ∃ B : Subalgebra Z (Matrix (Fin n) (Fin n) E), IsMulCommutative B ∧ IsSemisimpleRing B ∧
      (∀ a ∈ A, (ρ a).val ∈ B) ∧
      (∀ W : Submodule Z (Matrix (Fin n) (Fin n) E), (∀ a ∈ A, (ρ a).val ∈ W) →
        ∀ x ∈ B, x ∈ W) ∧
      ∀ g : G, ∀ x ∈ B, (ρ g).val * x * (ρ g⁻¹).val ∈ B := by
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := mul_comm' }
  let v := ((Units.coeHom _).comp ρ).comp A.subtype
  let f := MonoidAlgebra.lift Z _ A v
  let B := f.range
  have hgen (W : Submodule Z (Matrix (Fin n) (Fin n) E))
      (hw : ∀ a ∈ A, (ρ a).val ∈ W) (x) (hx : x ∈ B) : x ∈ W := by
    obtain ⟨r, rfl⟩ := hx
    change f r ∈ W
    induction r using MonoidAlgebra.induction_on with
    | of a => rw [MonoidAlgebra.lift_of]; exact hw a a.property
    | add a b ha hb => rw [map_add]; exact W.add_mem ha hb
    | smul c a ha => rw [map_smul]; exact W.smul_mem c ha
  have ha (a) (h : a ∈ A) : (ρ a).val ∈ B :=
    ⟨MonoidAlgebra.of Z A ⟨a, h⟩, MonoidAlgebra.lift_of v _⟩
  refine ⟨B, ?_, ?_, ha, hgen, ?_⟩
  · refine ⟨⟨fun x y => ?_⟩⟩
    obtain ⟨a, rfl⟩ := f.rangeRestrict_surjective x
    obtain ⟨b, rfl⟩ := f.rangeRestrict_surjective y
    rw [← map_mul, ← map_mul, mul_comm a b]
  · have : NeZero (Nat.card A : Z) := ⟨by exact_mod_cast (Nat.card_pos (α := A)).ne'⟩
    exact RingHom.isSemisimpleRing_of_surjective f.rangeRestrict.toRingHom
      f.rangeRestrict_surjective
  intro g x hx
  let F : Matrix (Fin n) (Fin n) E →ₗ[Z] Matrix (Fin n) (Fin n) E :=
    { toFun := fun m => (ρ g).val * m * (ρ g⁻¹).val
      map_add' := fun a b => by rw [mul_add, add_mul]
      map_smul' := fun c a => by rw [mul_smul_comm, smul_mul_assoc]; rfl }
  apply hgen (B.toSubmodule.comap F) _ x hx
  intro a h
  change (ρ g).val * (ρ a).val * (ρ g⁻¹).val ∈ B
  simpa only [map_mul, Units.val_mul] using ha _ (Subgroup.Normal.conj_mem a h g)

omit [Finite G] in
private theorem proper_corner [NeZero n] (ρ : G →* (Matrix (Fin n) (Fin n) E)ˣ)
    (B : Subalgebra Z (Matrix (Fin n) (Fin n) E)) [IsMulCommutative B] [IsSemisimpleRing B]
    (hB : ¬IsField B)
    (hn : ∀ g : G, ∀ x ∈ B, (ρ g).val * x * (ρ g⁻¹).val ∈ B) :
    ∃ e : Matrix (Fin n) (Fin n) E, e ≠ 0 ∧ e ≠ 1 ∧ e * e = e ∧
      ∀ g, e * (ρ g).val * e = e * (ρ g).val ∨ e * (ρ g).val * e = 0 := by
  let : CommRing B := { (inferInstance : Ring B) with mul_comm := mul_comm' }
  obtain ⟨e, he0, he1, he, hx⟩ := exists_proper_idempotent B hB
  refine ⟨e.val, fun h => he0 (Subtype.ext h), fun h => he1 (Subtype.ext h),
    congrArg Subtype.val he, ?_⟩
  intro g
  let a := (ρ g).val
  let b := (ρ g⁻¹).val
  have hba : b * a = 1 := by simp [b, a, ← Units.val_mul]
  let z : B := ⟨a * e.val * b, hn g e.val e.property⟩
  have hz : z * z = z := by
    apply Subtype.ext
    change a * e.val * b * (a * e.val * b) = a * e.val * b
    have he' : e.val * e.val = e.val := congrArg Subtype.val he
    rw [← mul_assoc, ← mul_assoc, mul_assoc (a * e.val) b a, hba, mul_one,
      mul_assoc a e.val e.val, he']
  have hz' : (e * z).val * a = e.val * a * e.val := by
    change e.val * (a * e.val * b) * a = _
    rw [mul_assoc, mul_assoc (a * e.val) b a, hba, mul_one, mul_assoc]
  rcases hx z hz with h | h
  · left
    rw [← show a = (ρ g).val from rfl, ← hz', h]
  · right
    change e.val * a * e.val = 0
    rw [← hz', h]
    exact zero_mul _

end Compression

-- From a hyperelementary group that spans a matrix algebra to one, in size `l ≤ n`, with a normal
-- subgroup `A` that contains its centralizer and spans a field.
public theorem exists_primitive_configuration {Z E G : Type} [Field Z] [CharZero Z]
    [DivisionRing E] [Algebra Z E] [Group G] [Finite G] {n p : ℕ} [NeZero n] (hp : p.Prime)
    (ρ : G →* (Matrix (Fin n) (Fin n) E)ˣ)
    (hs : ∀ W : Submodule Z (Matrix (Fin n) (Fin n) E), (∀ g, (ρ g).val ∈ W) → ∀ x, x ∈ W)
    (C : Subgroup G) [C.Normal] (hc : IsMulCommutative C)
    (hpow : ∀ g : G, ∃ k : ℕ, g ^ p ^ k ∈ C) :
    ∃ (l : ℕ) (_ : NeZero l) (H : Type) (_ : Group H) (_ : Finite H)
      (π : H →* (Matrix (Fin l) (Fin l) E)ˣ) (A : Subgroup H) (_ : A.Normal)
      (L : Type) (_ : Field L) (_ : Algebra Z L) (ι : L →ₐ[Z] Matrix (Fin l) (Fin l) E),
      l ≤ n ∧ Function.Injective π ∧
      (∀ W : Submodule Z (Matrix (Fin l) (Fin l) E), (∀ g, (π g).val ∈ W) → ∀ x, x ∈ W) ∧
      Subgroup.centralizer (A : Set H) ≤ A ∧ IsPGroup p (H ⧸ A) ∧
      (∀ a ∈ A, (π a).val ∈ ι.range) ∧
      ∀ W : Submodule Z (Matrix (Fin l) (Fin l) E), (∀ a ∈ A, (π a).val ∈ W) →
        ∀ x : L, ι x ∈ W := by
  let : Fact p.Prime := ⟨hp⟩
  have hn0 := NeZero.ne n
  revert hn0
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    intro hn0
    let : NeZero n := ⟨hn0⟩
    let H := ρ.range
    let N := C.map ρ.rangeRestrict
    have : Finite H := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
    have : N.Normal := Subgroup.Normal.map inferInstance _ ρ.rangeRestrict_surjective
    have : IsMulCommutative N := C.map_isMulCommutative ρ.rangeRestrict
    have hn (g : H) : ∃ k : ℕ, g ^ p ^ k ∈ N := by
      obtain ⟨x, rfl⟩ := ρ.rangeRestrict_surjective g
      obtain ⟨k, hk⟩ := hpow x
      exact ⟨k, x ^ p ^ k, hk, map_pow _ _ _⟩
    have hquot (A : Subgroup H) [A.Normal] (h : N ≤ A) : IsPGroup p (H ⧸ A) := by
      intro g
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A g
      obtain ⟨k, hk⟩ := hn x
      exact ⟨k, by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (h hk)⟩
    have : Group.IsNilpotent (H ⧸ N) := (hquot N le_rfl).isNilpotent
    obtain ⟨A, hNA, hAn, hAc, hcent⟩ := exists_selfcentralizing_over N
    have hsH : ∀ W : Submodule Z (Matrix (Fin n) (Fin n) E),
        (∀ g : H, (H.subtype g).val ∈ W) → ∀ x, x ∈ W :=
      fun W hW => hs W fun g => hW (ρ.rangeRestrict g)
    obtain ⟨B, hBc, hBs, hBA, hgen, hnorm⟩ := abelian_span (Z := Z) H.subtype A
    by_cases hfield : IsField B
    · let : Field B := hfield.toField
      refine ⟨n, inferInstance, H, inferInstance, inferInstance, H.subtype, A, hAn,
        B, inferInstance, inferInstance, B.val, le_rfl, H.subtype_injective, hsH, hcent,
        hquot A hNA, ?_, ?_⟩
      · exact fun a ha => ⟨⟨_, hBA a ha⟩, rfl⟩
      · exact fun W hW x => hgen W hW x x.property
    obtain ⟨e, he0, he1, he, hor⟩ := proper_corner H.subtype B hfield hnorm
    obtain ⟨l, hl, S, π, hln, hπ⟩ := compress_span H.subtype hsH e he0 he1 he hor
    let M := A.comap S.subtype
    have hM : IsMulCommutative M := by
      refine ⟨⟨fun x y => Subtype.ext (Subtype.ext ?_)⟩⟩
      exact congrArg (fun a : A => a.val)
        (mul_comm' (⟨x.val.val, x.property⟩ : A) ⟨y.val.val, y.property⟩)
    have hpM (g : S) : ∃ k : ℕ, g ^ p ^ k ∈ M := by
      obtain ⟨k, hk⟩ := hn g.val
      exact ⟨k, by change (g ^ p ^ k : S).val ∈ A; rw [Subgroup.coe_pow]; exact hNA hk⟩
    obtain ⟨d, hd, T, hT, ht, τ, D, hD, F, hF, hZ, f, hdl, hrest⟩ :=
      ih l hln π hπ M hM hpM hl.out
    exact ⟨d, hd, T, hT, ht, τ, D, hD, F, hF, hZ, f, hdl.trans hln.le, hrest⟩

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

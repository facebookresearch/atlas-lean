/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidEndomorphism.Squares
public import MathlibExt.GroupTheory.ArtinGroup.LawrenceKrammer.Faithfulness
public import Mathlib.RingTheory.Ideal.Quotient.Index
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule

/-!
# An integral form of the Lawrence–Krammer representation

Take the local ring of `ℤ[X]` at the kernel of evaluation at one modulo two.
At `q = 1/3` the generator matrices are defined over this ring. Their reductions
are involutions, so their determinants are units and the pure subgroup reduces
to the identity.
-/

noncomputable section

namespace CoxeterMatrix.ArtinGroup.Braid

open Polynomial Matrix

private abbrev Poly := Polynomial ℤ
private def residue : Poly →+* ZMod 2 := eval₂RingHom (Int.castRingHom (ZMod 2)) 1
private abbrev J := RingHom.ker residue
local instance instPrime : J.IsPrime := RingHom.ker_isPrime residue
private abbrev R := Localization.AtPrime J

private def source : Poly →+* RatFunc ℝ := (algebraMap (Polynomial ℝ) (RatFunc ℝ)).comp
  (Polynomial.mapRingHom (Int.castRingHom ℝ))

private theorem source_injective : Function.Injective source :=
  (RatFunc.algebraMap_injective ℝ).comp (Polynomial.map_injective _ Int.cast_injective)

private theorem nonzero (x : J.primeCompl) : IsUnit (source x) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  have e := source_injective (h.trans (map_zero source).symm)
  exact x.2 (e.symm ▸ J.zero_mem)

private def embed : R →+* RatFunc ℝ := IsLocalization.lift nonzero
private def reduce : R →+* ZMod 2 := IsLocalization.lift (M := J.primeCompl) (g := residue)
  (fun x => isUnit_iff_ne_zero.mpr x.2)

private theorem embed_injective : Function.Injective embed := by
  apply (IsLocalization.lift_injective_iff nonzero).mpr
  intro x y
  rw [source_injective.eq_iff]
  constructor
  · intro h
    have hh := congrArg embed h
    rw [embed, IsLocalization.lift_eq, IsLocalization.lift_eq] at hh
    exact source_injective hh
  exact congrArg _

private theorem unit_iff (x : R) : IsUnit x ↔ reduce x ≠ 0 := by
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq J.primeCompl x
  rw [IsLocalization.AtPrime.isUnit_mk'_iff R J]
  have h := congrArg reduce (IsLocalization.mk'_spec R a b)
  rw [map_mul, reduce, IsLocalization.lift_eq, IsLocalization.lift_eq] at h
  change residue a ≠ 0 ↔ _
  rw [← h, mul_ne_zero_iff]
  exact ⟨fun v => v.1, fun v => ⟨v, b.2⟩⟩

private theorem finite (k : ℕ) : Finite (R ⧸ (RingHom.ker reduce) ^ k) := by
  have : Finite (R ⧸ RingHom.ker reduce) := Finite.of_injective _
    (RingHom.quotientKerEquivRange reduce).injective
  exact Ideal.finite_quotient_pow (Ideal.fg_of_isNoetherianRing _) k

private theorem params : ∃ q t : R, embed q = RatFunc.C (1/3 : ℝ) ∧ reduce q = 1 ∧
    embed t = RatFunc.X ∧ reduce t = 1 := by
  have hu : IsUnit (3 : R) := (unit_iff _).mpr (by rw [map_ofNat]; decide)
  obtain ⟨q, hq⟩ := hu.exists_right_inv
  refine ⟨q, algebraMap Poly R Polynomial.X, ?_, ?_, ?_, ?_⟩
  · have hh := congrArg embed hq
    rw [map_mul, map_ofNat, map_one] at hh
    rw [map_div₀, map_one, map_ofNat, eq_div_iff (by norm_num : (3 : RatFunc ℝ) ≠ 0),
      mul_comm, hh]
  · have hh := congrArg reduce hq
    rwa [map_mul, map_ofNat, map_one, show (3 : ZMod 2) = 1 by decide, one_mul] at hh
  · rw [embed, IsLocalization.lift_eq]; simp [source]
  · rw [reduce, IsLocalization.lift_eq]; simp [residue]

private theorem apply_column {C D : Type*} [CommRing C] [CommRing D] (f : C →+* D) (q t : C)
    (n k i j : ℕ) (a : LawrenceKrammerIndex n) :
    f (lawrenceKrammerColumn n q t k i j a) = lawrenceKrammerColumn n (f q) (f t) k i j a := by
  unfold lawrenceKrammerColumn
  split_ifs <;> simp [lawrenceKrammerVector, apply_ite f]

variable {n : ℕ}

private abbrev P := LawrenceKrammerIndex

-- Swap `k` and `k+1` on unordered pairs, retaining increasing order.
private def move (k : Fin (n - 1)) (p : P n) : P n :=
  if h₀ : p.1.1.val = k ∧ p.1.2.val = k.val + 1 then p
  else if h : p.1.2.val = k then ⟨(p.1.1, ⟨k.val + 1, by omega⟩), by
    have hp : p.1.1.val < p.1.2.val := p.2
    change p.1.1.val < k.val + 1
    omega⟩
  else if h : p.1.2.val = k.val + 1 ∧ p.1.1.val < k then ⟨(p.1.1, ⟨k.val, by omega⟩), h.2⟩
  else if h : p.1.1.val = k then ⟨(⟨k.val + 1, by omega⟩, p.1.2), by
    have hp : p.1.1.val < p.1.2.val := p.2
    change k.val + 1 < p.1.2.val
    omega⟩
  else if h : p.1.1.val = k.val + 1 then ⟨(⟨k.val, by omega⟩, p.1.2), by
    have hp : p.1.1.val < p.1.2.val := p.2
    change k.val < p.1.2.val
    omega⟩
  else p

private def act (k a b : ℕ) : ℕ × ℕ :=
  if a = k ∧ b = k + 1 then (a, b)
  else if b = k then (a, k + 1)
  else if b = k + 1 ∧ a < k then (a, k)
  else if a = k then (k + 1, b)
  else if a = k + 1 then (k, b)
  else (a, b)

private def pos (p : P n) := (p.1.1.val, p.1.2.val)

private theorem coords (k : Fin (n - 1)) (p : P n) :
    pos (move k p) = act k (pos p).1 (pos p).2 := by
  unfold pos move act
  dsimp only
  split_ifs <;> rfl

private theorem invol (k a b : ℕ) (h : a < b) : act k (act k a b).1 (act k a b).2 = (a, b) := by
  generalize hh : act k a b = z
  unfold act at hh
  split_ifs at hh <;> subst z <;> unfold act <;> dsimp only <;> grind

private theorem move_move (k : Fin (n - 1)) (p : P n) : move k (move k p) = p := by
  have hi : Function.Injective (@pos n) := by
    intro a b h
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
  apply hi
  rw [coords, coords]
  exact invol k _ _ p.2

private def reduced (n : ℕ) (k : Fin (n - 1)) : Matrix (P n) (P n) (ZMod 2) :=
  Matrix.of fun i j => lawrenceKrammerColumn n 1 1 k.val j.1.1.val j.1.2.val i

private theorem entry (k : Fin (n - 1)) (i j : P n) :
    reduced n k i j = if i = move k j then 1 else 0 := by
  have hj := j.2
  unfold reduced
  rw [Matrix.of_apply]
  unfold lawrenceKrammerColumn move
  split_ifs <;> simp_all [lawrenceKrammerVector, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]

private theorem involution (n : ℕ) (k : Fin (n - 1)) : reduced n k * reduced n k = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [entry]
  simp [mul_ite, move_move]

private abbrev lk (n : ℕ) := lawrenceKrammerMatrix n (1/3) (by norm_num)

private theorem generator_lift (n : ℕ) (k : Fin (n - 1)) :
    ∃ M : GeneralLinearGroup (P n) R,
      GeneralLinearGroup.map embed M = lk n (of (CoxeterMatrix.A (n - 1)) k) ∧
      GeneralLinearGroup.map reduce M ^ 2 = 1 := by
  obtain ⟨q, t, hq, hq', ht, ht'⟩ := params
  let A : Matrix (P n) (P n) R := Matrix.of fun i j =>
    lawrenceKrammerColumn n q t k.val j.1.1.val j.1.2.val i
  have hr : reduce.mapMatrix A = reduced n k := by
    ext i j
    change reduce (lawrenceKrammerColumn _ _ _ _ _ _ _) = _
    rw [apply_column, hq', ht']; rfl
  have hu : IsUnit A.det := by
    rw [unit_iff, RingHom.map_det, hr, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
    exact IsUnit.of_mul_eq_one _ (involution n k)
  refine ⟨GeneralLinearGroup.mk'' A hu, ?_, ?_⟩
  · apply GeneralLinearGroup.ext
    intro i j
    change embed (lawrenceKrammerColumn n q t k.val j.1.1.val j.1.2.val i) = _
    rw [apply_column, hq, ht, lk, lawrenceKrammerMatrix_of_apply]
  · rw [sq]
    apply Units.ext
    change reduce.mapMatrix A * reduce.mapMatrix A = 1
    rw [hr, involution]

private theorem lift_rep (n : ℕ) :
    ∃ ρ : (CoxeterMatrix.A (n - 1)).ArtinGroup →* GeneralLinearGroup (P n) R,
      Function.Injective ρ ∧ ∀ k, GeneralLinearGroup.map reduce
        (ρ (of (CoxeterMatrix.A (n - 1)) k)) ^ 2 = 1 := by
  let j := GeneralLinearGroup.map (n := P n) embed
  have hj : Function.Injective j := Units.map_injective fun _ _ h =>
    Matrix.ext fun i k => embed_injective (congrFun (congrFun h i) k)
  let a := of (CoxeterMatrix.A (n - 1))
  have hle : ⊤ ≤ j.range.comap (lk n) := by
    rw [← show Subgroup.closure (Set.range a) = ⊤ from PresentedGroup.closure_range_of _,
      Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨M, hM, _⟩ := generator_lift n k
    exact ⟨M, hM⟩
  choose r hr using (show ∀ p, ∃ M, j M = lk n p from fun p => hle (Subgroup.mem_top p))
  let ρ : (CoxeterMatrix.A (n - 1)).ArtinGroup →* GeneralLinearGroup (P n) R :=
    { toFun := r
      map_one' := hj (by rw [hr, map_one, map_one])
      map_mul' := fun x y => hj (by rw [hr, map_mul, map_mul, hr, hr]) }
  refine ⟨ρ, ?_, fun k => ?_⟩
  · intro x y h
    apply lawrenceKrammerMatrix_injective n (1/3) (by norm_num) (by norm_num)
    change lk n x = lk n y
    rw [← hr, ← hr]
    exact congrArg j h
  · obtain ⟨M, hM, hr'⟩ := generator_lift n k
    have e : ρ (a k) = M := hj ((hr _).trans hM.symm)
    exact e.symm ▸ hr'

/-- For `n > 0` there is a faithful representation of braids on `n + 1` strands over
a commutative ring with an ideal containing two, with finite quotients by all its
powers and zero intersection of these powers. Pure braids reduce to the identity. -/
public theorem integral_representation (hn : 0 < n) :
    ∃ (A : Type) (_ : CommRing A) (I : Ideal A)
      (ρ : (CoxeterMatrix.A n).ArtinGroup →* GeneralLinearGroup (LawrenceKrammerIndex (n + 1)) A),
      Function.Injective ρ ∧ (2 : A) ∈ I ∧ (∀ k : ℕ, Finite (A ⧸ I ^ k)) ∧
      (⨅ k : ℕ, I ^ k) = ⊥ ∧ ∀ x, strand n x = 1 → ∀ i j, ((ρ x).val - 1) i j ∈ I := by
  obtain ⟨ρ, hρ, hs⟩ := lift_rep (n + 1)
  refine ⟨R, inferInstance, RingHom.ker reduce, ρ, hρ, ?_, finite,
    Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_isPrime reduce).ne_top, ?_⟩
  · rw [RingHom.mem_ker, map_ofNat]; decide
  · let f := (GeneralLinearGroup.map reduce).comp ρ
    have hl : (strand n).ker ≤ f.ker := by
      rw [pure_normal hn]
      apply Subgroup.normalClosure_le_normal
      rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
      exact hs _
    intro x hx i j
    have he : f x = 1 := hl hx
    have hm : reduce.mapMatrix (ρ x).val = 1 := congrArg Units.val he
    have hz : reduce.mapMatrix ((ρ x).val - 1) = 0 := by rw [map_sub, hm, map_one, sub_self]
    exact congrFun (congrFun hz i) j

end CoxeterMatrix.ArtinGroup.Braid

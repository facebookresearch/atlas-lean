/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public noncomputable section

/-!
# Specialisation to a point of a Zariski closure
-/

namespace MathlibExt.RingTheory.Specialisation.Internal

open IsLocalRing Algebra

universe u
variable {k F : Type u} [Field k] [Field F]

private theorem exists_retraction [IsAlgClosed k] [Algebra k F] (x : F) :
    ∃ f : Algebra.adjoin k {x} →+* k, ∀ a : k, f (algebraMap k _ a) = a := by
  let A := Algebra.adjoin k {x}
  have : Algebra.FiniteType k A := .adjoin_of_finite (Set.finite_singleton x)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType k (A ⧸ m) := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  have : Algebra.IsIntegral k (A ⧸ m) := Algebra.IsIntegral.of_finite k _
  let e := RingEquiv.ofBijective (algebraMap k (A ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk m), fun c ↦ e.symm_apply_apply c⟩

private def Sound (R : Subring (F × k)) : Prop := ∀ a : k, ((0, a) : F × k) ∈ R → a = 0

private theorem exists_max (R : Subring (F × k)) (hs : Sound R) :
    ∃ S : Subring (F × k), R ≤ S ∧ Sound S ∧ ∀ T : Subring (F × k), S ≤ T → Sound T → T ≤ S := by
  let R₀ : {R : Subring (F × k) // Sound R} := ⟨R, hs⟩
  suffices ∃ S, R₀ ≤ S ∧ IsMax S by
    obtain ⟨S, h, hS⟩ := this
    exact ⟨S.val, h, S.property, fun T hT ht ↦ hS (b := ⟨T, ht⟩) hT⟩
  refine zorn_le_nonempty_Ici₀ R₀ ?_ _ le_rfl
  intro c _ hc y hy
  have : Nonempty c := ⟨⟨y, hy⟩⟩
  have hdir : Directed (· ≤ ·) (fun i : c ↦ i.val.val) :=
    hc.directed.mono_comp _ (fun _ _ h ↦ h)
  refine ⟨⟨⨆ i : c, i.val.val, ?_⟩, fun z hz ↦ le_iSup (fun i : c ↦ i.val.val) ⟨z, hz⟩⟩
  intro a ha
  obtain ⟨i, hi⟩ := (Subring.mem_iSup_of_directed hdir).mp ha
  exact i.val.property a hi

private theorem exists_place [IsAlgClosed k] (i : k →+* F)
    (R : Subring (F × k)) (hc : ∀ a : k, (i a, a) ∈ R) (hs : Sound R) :
    ∃ (B : ValuationSubring F) (f : B →+* k),
    ∀ (x : F) (a : k), (x, a) ∈ R → ∃ hx : x ∈ B, f ⟨x, hx⟩ = a := by
  obtain ⟨S, hRS, hS, hmax⟩ := exists_max R hs
  let A := S.map (RingHom.fst F k)
  let I : Ideal A :=
    { carrier := {x | (x.val, 0) ∈ S}
      zero_mem' := S.zero_mem
      add_mem' := fun {x y} hx hy ↦ by
        change (x.val + y.val, 0) ∈ S
        simpa only [Prod.mk_add_mk, add_zero] using S.add_mem hx hy
      smul_mem' := by
        rintro ⟨x, ⟨⟨y, a⟩, hy, rfl⟩⟩ z hz
        change (y * z.val, 0) ∈ S
        simpa only [Prod.mk_mul_mk, mul_zero] using S.mul_mem hy hz }
  have hI : I ≠ ⊤ := by
    intro he
    have h1 : ((1, 0) : F × k) ∈ S := (show (1 : A) ∈ I by rw [he]; trivial)
    apply one_ne_zero (α := k)
    apply hS
    simpa only [Prod.mk_sub_mk, sub_self, sub_zero] using
      S.sub_mem (show ((1, 1) : F × k) ∈ S from S.one_mem) h1
  obtain ⟨B, hB, hBI⟩ := I.image_subset_nonunits_valuationSubring hI
  have hB' : ∀ {x a}, (x, a) ∈ S → x ∈ B := fun {x a} hx ↦ hB ⟨(x, a), hx, rfl⟩
  let iB := i.codRestrict B.toSubring (fun a ↦ hB' (hRS (hc a)))
  let r : B →+* ResidueField B := residue B
  let : Algebra k (ResidueField B) := (r.comp iB).toAlgebra
  have hres : ∀ (x : F) (a : k) (h : (x, a) ∈ S),
      r ⟨x, hB' h⟩ = algebraMap k (ResidueField B) a := by
    intro x a h
    change r _ = r (iB a)
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
    refine hBI ⟨⟨x - i a, ⟨(x, a) - (i a, a), S.sub_mem h (hRS (hc a)), rfl⟩⟩, ?_, rfl⟩
    change (x - i a, 0) ∈ S
    simpa only [Prod.mk_sub_mk, sub_self] using S.sub_mem h (hRS (hc a))
  have hex : ∀ x : B, ∃ a : k, (x.val, a) ∈ S := by
    intro x
    let D := Algebra.adjoin k {r x}
    obtain ⟨g, hg⟩ := exists_retraction (k := k) (r x)
    let T := D.toSubring.comap r
    let h : T →+* D := (r.comp T.subtype).codRestrict D.toSubring (fun y ↦ y.property)
    let φ : T →+* F × k := (B.toSubring.subtype.comp T.subtype).prod (g.comp h)
    have hφ : S ≤ φ.range := by
      rintro ⟨y, a⟩ hy
      have h1 := hres _ _ hy
      let y' : T := ⟨⟨y, hB' hy⟩, show r ⟨y, hB' hy⟩ ∈ D by rw [h1]; exact D.algebraMap_mem a⟩
      have hh : h y' = algebraMap k D a := Subtype.ext h1
      exact ⟨y', Prod.ext rfl (show g (h y') = a by rw [hh, hg])⟩
    have ht : Sound φ.range := by
      rintro a ⟨y, he⟩
      have hy : y = 0 := Subtype.ext (Subtype.ext (congrArg Prod.fst he))
      rw [hy, map_zero] at he
      exact (congrArg Prod.snd he).symm
    let x' : T := ⟨x, Algebra.self_mem_adjoin_singleton k (r x)⟩
    exact ⟨_, hmax _ hφ ht (show φ x' ∈ φ.range from ⟨x', rfl⟩)⟩
  choose f hf using hex
  have hunique : ∀ x : B, ∀ a : k, (x.val, a) ∈ S → f x = a := by
    intro x a ha
    apply sub_eq_zero.mp
    apply hS
    simpa only [Prod.mk_sub_mk, sub_self] using S.sub_mem (hf x) ha
  let g : B →+* k :=
    { toFun := f
      map_zero' := hunique _ _ S.zero_mem
      map_one' := hunique _ _ S.one_mem
      map_add' := fun x y ↦ hunique _ _ (S.add_mem (hf x) (hf y))
      map_mul' := fun x y ↦ hunique _ _ (S.mul_mem (hf x) (hf y)) }
  exact ⟨B, g, fun x a hx ↦ ⟨hB' (hRS hx), hunique _ _ (hRS hx)⟩⟩

variable {ι : Type u}

-- A limit relation for functions `ι → k`: limits are unique, constants are their own limits,
-- limits respect sums and products, and every family of nonzero vectors in `kⁿ` can be rescaled so
-- that its coordinates have limits, not all zero.
structure ScalarLimit (k ι : Type u) [Field k] where
  -- The scalar function has the indicated finite limit.
  lim : (ι → k) → k → Prop
  unique : ∀ {f x y}, lim f x → lim f y → x = y
  const : ∀ x, lim (fun _ ↦ x) x
  add : ∀ {f g x y}, lim f x → lim g y → lim (fun i ↦ f i + g i) (x + y)
  mul : ∀ {f g x y}, lim f x → lim g y → lim (fun i ↦ f i * g i) (x * y)
  normalise : ∀ {n : ℕ} (v : ι → Fin n → k), (∀ i, v i ≠ 0) →
    ∃ (c : ι → k) (w : Fin n → k), w ≠ 0 ∧ ∀ j, lim (fun i ↦ c i * v i j) (w j)

private theorem nonzero_coord (q : (ι → k) →+* F) {n : ℕ} (v : ι → Fin n → k)
    (hv : ∀ i, v i ≠ 0) : ∃ j, q (fun i ↦ v i j) ≠ 0 := by
  classical
  by_contra! h
  have h1 : (∏ j : Fin n, (1 - (fun i ↦ v i j) * (fun i ↦ (v i j)⁻¹) : ι → k)) = 0 := by
    ext i
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (hv i)
    change v i j ≠ 0 at hj
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  apply one_ne_zero (α := F)
  simpa only [map_prod, map_sub, map_one, map_mul, h, zero_mul, sub_zero, Finset.prod_const_one,
    map_zero] using congrArg q h1

private theorem normalise (q : (ι → k) →+* F) (B : ValuationSubring F) (f : B →+* k)
    {n : ℕ} (v : ι → Fin n → k) (hv : ∀ i, v i ≠ 0) :
    ∃ (c : ι → k) (w : Fin n → k), w ≠ 0 ∧ ∀ j,
      ∃ h : q (fun i ↦ c i * v i j) ∈ B, f ⟨_, h⟩ = w j := by
  classical
  let x := fun j ↦ q (fun i ↦ v i j)
  obtain ⟨j₀, hj₀⟩ := nonzero_coord q v hv
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j ↦ B.valuation (x j))
    ⟨j₀, Finset.mem_univ _⟩
  have hdiv : ∀ j, ∃ a : B, a.val * x m = x j := fun j ↦
    (B.valuation_le_iff _ _).mp (hm j (Finset.mem_univ j))
  choose a ha using hdiv
  have h0 : x m ≠ 0 := fun h ↦ hj₀ (by change x j₀ = 0; rw [← ha j₀, h, mul_zero])
  have h1 : a m = 1 := Subtype.ext (mul_right_cancel₀ h0 ((ha m).trans (one_mul _).symm))
  let c := fun i ↦ (v i m)⁻¹
  have hcm : q c * x m = 1 := by
    apply mul_right_cancel₀ h0
    rw [one_mul]
    change q c * q (fun i ↦ v i m) * q (fun i ↦ v i m) = q (fun i ↦ v i m)
    rw [← map_mul, ← map_mul]
    congr 1
    funext i
    by_cases hi : v i m = 0 <;> simp [c, hi]
  refine ⟨c, fun j ↦ f (a j), fun h ↦ one_ne_zero (α := k) ?_, fun j ↦ ?_⟩
  · simpa only [h1, map_one, Pi.zero_apply] using congrFun h m
  · have hj : q (fun i ↦ c i * v i j) = (a j).val := by
      change q (c * (fun i ↦ v i j)) = _
      rw [map_mul]
      change q c * x j = _
      rw [← ha j, mul_left_comm, hcm, mul_one]
    exact ⟨hj.symm ▸ (a j).property, congrArg f (Subtype.ext hj)⟩

-- Let `k` be algebraically closed, `A` a `k`-algebra that is a domain, `g` an injective
-- `k`-algebra map from `A` to the functions `ι → k`, and `e : A → k` a `k`-algebra map. Some
-- `ScalarLimit` has `g a` tending to `e a` for every `a ∈ A`.
theorem ScalarLimit.exists_of_injective [IsAlgClosed k] {A : Type u} [CommRing A] [IsDomain A]
    [Algebra k A] (g : A →ₐ[k] (ι → k)) (hg : Function.Injective g) (e : A →ₐ[k] k) :
    ∃ L : ScalarLimit k ι, ∀ a, L.lim (g a) (e a) := by
  let M := (nonZeroDivisors A).map g.toMonoidHom
  have hd : Disjoint ((⊥ : Ideal (ι → k)) : Set (ι → k)) M := by
    rw [Set.disjoint_left]
    rintro _ h ⟨a, ha, rfl⟩
    exact nonZeroDivisors.ne_zero ha (hg ((Ideal.mem_bot.mp h).trans (map_zero g).symm))
  obtain ⟨p, hp, -, hd'⟩ := Ideal.exists_le_prime_disjoint _ M hd
  let K := FractionRing ((ι → k) ⧸ p)
  let q : (ι → k) →+* K := (algebraMap _ K).comp (Ideal.Quotient.mk p)
  have hq : ∀ a, q (g a) = 0 → a = 0 := by
    intro a ha
    by_contra han
    have hpa : g a ∈ p := Ideal.Quotient.eq_zero_iff_mem.mp
      ((IsFractionRing.injective _ K) (ha.trans (map_zero _).symm))
    exact Set.disjoint_left.mp hd' hpa ⟨a, mem_nonZeroDivisors_of_ne_zero han, rfl⟩
  let i := q.comp (algebraMap k (ι → k))
  let R := ((q.comp g.toRingHom).prod e.toRingHom).range
  have hs : Sound R := by
    rintro a ⟨x, hx⟩
    have hx0 := hq x (congrArg Prod.fst hx)
    exact (show e x = a from congrArg Prod.snd hx).symm.trans (hx0 ▸ map_zero e)
  have hc : ∀ a, (i a, a) ∈ R := by
    intro a
    refine ⟨algebraMap k A a, Prod.ext ?_ ?_⟩
    · exact congrArg q (g.commutes a)
    · exact e.commutes a
  obtain ⟨B, f, hf⟩ := exists_place i R hc hs
  let L : ScalarLimit k ι :=
    { lim := fun v x ↦ ∃ h : q v ∈ B, f ⟨q v, h⟩ = x
      unique := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ hx.symm.trans hy
      const := fun a ↦ hf _ _ (hc a)
      add := by
        rintro v w x y ⟨hv, rfl⟩ ⟨hw, rfl⟩
        change ∃ h : q (v+w) ∈ B, f ⟨_, h⟩ = _
        rw [map_add]
        exact ⟨B.toSubring.add_mem hv hw, map_add f ⟨_, hv⟩ ⟨_, hw⟩⟩
      mul := by
        rintro v w x y ⟨hv, rfl⟩ ⟨hw, rfl⟩
        change ∃ h : q (v*w) ∈ B, f ⟨_, h⟩ = _
        rw [map_mul]
        exact ⟨B.toSubring.mul_mem hv hw, map_mul f ⟨_, hv⟩ ⟨_, hw⟩⟩
      normalise := Specialisation.Internal.normalise q B f }
  exact ⟨L, fun a ↦ hf _ _ ⟨a, rfl⟩⟩

end MathlibExt.RingTheory.Specialisation.Internal

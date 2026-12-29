/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Select
public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Plane

/-!
# Dimension four

For `q = p ^ k` with `p` prime, `p ≥ 5` and `k ≥ 2`, a light weight with all exponents below `q`
cannot be silent in dimension four (`no_light`). In the nonsplit case, a quadratic block and the
two rational eigenvalues supplied by `select` give a projective element to which `missing`
applies.
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Four

open Matrix Module Row Flags Spectral

variable {F E : Type} [Field F] [Field E] [Finite F] [Finite E] [Algebra F E]
    {p k r h : ℕ}

private lemma choose_pair (hE : finrank F E = 2) (a b : Fˣ) (hr : r.Prime)
    (hdiv : r ∣ Nat.card F ^ 2 - 1) (hprim : ¬ r ∣ Nat.card F - 1) :
    ∃ z : E, z ≠ 0 ∧ z ^ Nat.card F ≠ z ∧ Algebra.norm F z * (a.val * b.val) = 1 := by
  obtain ⟨x,hx⟩ := FiniteField.norm_surjective F E (a.val*b.val)⁻¹
  have hn : x ≠ 0 := by
    intro he; rw [he,Algebra.norm_zero] at hx
    exact inv_ne_zero (mul_ne_zero a.ne_zero b.ne_zero) hx.symm
  have ht : Algebra.norm F x * (a.val*b.val) =
    1 := by rw [hx,inv_mul_cancel₀ (mul_ne_zero a.ne_zero b.ne_zero)]
  by_cases h : x ^ Nat.card F = x
  · obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
    have hd : r ∣ orderOf u := by
      rw [hu,Nat.card_units,Module.natCard_eq_pow_finrank (K := F) (V := E),hE]; exact hdiv
    let y := u ^ (orderOf u / r)
    have hy : orderOf y = r := orderOf_pow_orderOf_div (orderOf_pos u).ne' hd
    have h₀ := norm_one (F := F) y hy hr (by rwa [Nat.card_units])
    refine ⟨x*y.val,mul_ne_zero hn y.ne_zero,?_,by rw [map_mul,h₀,mul_one,ht]⟩
    intro hxy
    rw [mul_pow,h] at hxy
    have he := mul_left_cancel₀ hn hxy
    apply hprim
    rw [← hy,orderOf_dvd_iff_pow_eq_one]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    apply mul_right_cancel₀ y.ne_zero
    rw [← pow_succ,Nat.sub_add_cancel (Nat.card_pos (α := F)),he,one_mul]
  exact ⟨x,hn,h,ht⟩

omit [Finite F] in
private lemma norm_eq (hE : finrank F E = 2) (z : E) :
    algebraMap F E (Algebra.norm F z) = z * z ^ Nat.card F := by
  rw [FiniteField.algebraMap_norm_eq_pow_sum,hE]
  simp [Finset.sum_range_succ,pow_add]

private lemma spectrum (hE : finrank F E = 2) (a b : Fˣ) (hab : a ^ h ≠ b ^ h)
    (z : E) (hz : z ^ Nat.card F ≠ z) (hN : Algebra.norm F z * (a.val * b.val) = 1) :
    let w : Fin 4 → E := ![z, z ^ Nat.card F, algebraMap F E a.val, algebraMap F E b.val]
    ∃ (X : SL(4, F)) (P Q : Mat 4 E), ∀ m : ℕ,
      P * (algebraMap F E).mapMatrix X.val ^ m * Q = diagonal w ^ m := by
  classical
  intro w
  let _ := Fintype.ofFinite F
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  let ι := algebraMap F E
  have hf (x : E) : f x = x ^ Nat.card F := by
    simp only [f,FiniteField.coe_frobeniusAlgEquivOfAlgebraic,Nat.card_eq_fintype_card]
  have hz₀ (a : F) : z ≠ ι a := by
    intro he; apply hz; rw [← hf,he]; exact f.commutes a
  have hz₁ (a : F) : z ^ Nat.card F ≠ ι a := by
    rw [← hf]; exact fun he => hz₀ a (f.injective (he.trans (f.commutes a).symm))
  have hne : ι a.val ≠ ι b.val := by
    intro he; exact hab (congrArg (· ^ h) (Units.ext (ι.injective he)))
  have hi : Function.Injective w := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hz hij).elim
      | exact (hz hij.symm).elim
      | exact (hz₀ a.val hij).elim
      | exact (hz₀ b.val hij).elim
      | exact (hz₀ a.val hij.symm).elim
      | exact (hz₀ b.val hij.symm).elim
      | exact (hz₁ a.val hij).elim
      | exact (hz₁ b.val hij).elim
      | exact (hz₁ a.val hij.symm).elim
      | exact (hz₁ b.val hij.symm).elim
      | exact (hne hij).elim
      | exact (hne hij.symm).elim
  let T := (Algebra.lmul F E z).prodMap ((Algebra.lmul F F a.val).prodMap (Algebra.lmul F F b.val))
  let β := Module.finBasisOfFinrankEq F (E × F × F) (n := 4)
    (by rw [finrank_prod,finrank_prod,hE,finrank_self])
  have hd : LinearMap.det T = 1 := by
    unfold T
    rw [LinearMap.det_prodMap,LinearMap.det_prodMap,← Algebra.norm_apply,← Algebra.norm_apply,
      ← Algebra.norm_apply,Algebra.norm_self]
    exact hN
  let X := toSL β T hd
  let fst := LinearMap.fst F E (F × F)
  let snd := LinearMap.snd F E (F × F)
  let L : Fin 4 → (E × F × F →ₗ[F] E) := ![fst,f.toLinearMap.comp fst,
    (Algebra.linearMap F E).comp ((LinearMap.fst F F F).comp snd),
    (Algebra.linearMap F E).comp ((LinearMap.snd F F F).comp snd)]
  refine ⟨X,diagonalize β T (1,1,1) L w hi ?_ ?_⟩
  · intro i; fin_cases i <;> simp [L,fst,snd]
  intro i x; fin_cases i
  · rfl
  · change f (z*x.1) = z ^ Nat.card F * f x.1
    rw [map_mul,hf z]
  · exact map_mul ι a.val x.2.1
  exact map_mul ι b.val x.2.2

omit [Finite F] [Finite E] in
private lemma fixed {n : ℕ} (X : SL(n, F)) (P Q : Mat n E) (w : Fin n → E)
    (hd : ∀ m : ℕ, P * (algebraMap F E).mapMatrix X.val ^ m * Q = diagonal w ^ m)
    (m : ℕ) (hm : orderOf (QuotientGroup.mk' (Subgroup.center SL(n,
      F)) X) ∣ m) : ∀ i j, w i ^ m = w j ^ m := by
  have h₀ := hd 0
  rw [pow_zero,mul_one,pow_zero] at h₀
  have hZ : X^m ∈ Subgroup.center SL(n, F) := (QuotientGroup.eq_one_iff _).mp (by
    change (QuotientGroup.mk' (Subgroup.center SL(n, F)) (X^m)) = 1
    rw [map_pow]; exact orderOf_dvd_iff_pow_eq_one.mp hm)
  obtain ⟨c,_,hc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hZ
  let φ := algebraMap F E
  have hscalar : φ.mapMatrix (Matrix.scalar (Fin n) c) = φ c • (1 : Mat n E) := by
    ext i j; change φ (Matrix.scalar (Fin n) c i j) = _
    rw [Matrix.scalar_apply,diagonal_apply,Matrix.smul_apply,Matrix.one_apply]
    split <;> simp
  have he := hd m
  rw [← map_pow,← Matrix.SpecialLinearGroup.coe_pow,← hc,hscalar,mul_smul_comm,mul_one,
    smul_mul_assoc,h₀,diagonal_pow] at he
  have hval (i) : φ c = w i ^ m := by
    have hh := congrArg (fun A => A i i) he
    simpa only [Matrix.smul_apply,Matrix.one_apply,ite_true,smul_eq_mul,
      mul_one,diagonal_apply_eq,Pi.pow_apply] using hh
  exact fun i j => (hval i).symm.trans (hval j)

omit [Finite F] in
private lemma divides_units {n : ℕ} (X : SL(n, F)) (P Q : Mat n E) (w : Fin n → E)
    (hd : ∀ m : ℕ, P * (algebraMap F E).mapMatrix X.val ^ m * Q = diagonal w ^ m)
    (hne : ∀ i, w i ≠ 0) : orderOf (QuotientGroup.mk' (Subgroup.center SL(n,
      F)) X) ∣ Nat.card E - 1 := by
  have h₀ := hd 0
  rw [pow_zero,mul_one,pow_zero] at h₀
  have hh := hd (Nat.card E-1)
  have hw : w^(Nat.card E-1) = 1 := by
    ext i; rw [Pi.pow_apply,Pi.one_apply]
    let _ := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one _ (hne i)
  rw [diagonal_pow,hw,show diagonal (1 : Fin n → E) = 1 from diagonal_one,
    ← map_pow,← Matrix.SpecialLinearGroup.coe_pow] at hh
  have h₁ := _root_.mul_eq_one_comm.mp h₀
  have h' := congrArg (fun M : Mat n E => Q * M * P) hh
  rw [← mul_assoc,← mul_assoc,h₁,one_mul,mul_assoc,h₁,mul_one,mul_one,h₁] at h'
  apply orderOf_dvd_iff_pow_eq_one.mpr
  rw [← map_pow]
  suffices X^(Nat.card E-1) = 1 by rw [this,map_one]
  apply Subtype.ext
  ext i j
  apply (algebraMap F E).injective
  have h := congrArg (fun M : Mat n E => M i j) h'
  change algebraMap F E ((X^(Nat.card E-1)).val i j) = _ at h
  rw [Matrix.SpecialLinearGroup.coe_one,Matrix.one_apply,apply_ite
    (algebraMap F E),map_one,map_zero]
  exact h.trans Matrix.one_apply

private lemma test [Fact p.Prime] [CharP F p] (hp : 5 ≤ p) (hq : Nat.card F = p ^ k) (hk : 2 ≤ k)
    (hE : finrank F E = 2) (e : Fin 4 → ℕ) (he : ∀ i, e i < p ^ k) (hl : Light p e)
    (hbad : ¬ SplitPower.CanSplit p (oddCuts 4) e) (hs : Silent p F e) : False := by
  have hp' := (Fact.out : p.Prime)
  have hpo := hp'.odd_of_ne_two (by omega)
  obtain ⟨a,b,h,hh,hab,hfit⟩ := select hpo hq he hbad
  obtain ⟨r,hr,hd,hprim⟩ := Border.primitive_power (by omega : 2 < p) hk (by decide : 2 ≤ 2)
  rw [← hq] at hd hprim
  obtain ⟨z,hz₀,hz,hN⟩ := choose_pair hE a b hr hd (by simpa using hprim 1 (by decide) (by decide))
  let φ := algebraMap F E
  let w : Fin 4 → E := ![z,z ^ Nat.card F,φ a.val,φ b.val]
  obtain ⟨X,P,Q,hPQ⟩ := spectrum hE a b hab z hz hN
  have ht : (∏ i,w i) = 1 := by
    rw [Fin.prod_univ_four]
    change z * z ^ Nat.card F * φ a.val * φ b.val = 1
    rw [mul_assoc,← norm_eq hE,← map_mul,← map_mul,hN,map_one]
  have hw : ∀ i, w i ≠ 0 := fun i => Finset.prod_ne_zero_iff.mp (ht ▸ one_ne_zero : ∏ i,w i ≠ 0) i
    (Finset.mem_univ _)
  let x := QuotientGroup.mk' (Subgroup.center SL(4, F)) X
  have hdiv : orderOf x ∣ Nat.card E-1 := divides_units X P Q w hPQ hw
  have hprime : ¬ p ∣ orderOf x := by
    have hdv : p ∣ Nat.card E := by
      rw [Module.natCard_eq_pow_finrank (K := F) (V := E),hE,hq]
      exact dvd_pow (dvd_pow_self p (by omega : k ≠ 0)) (by decide : 2 ≠ 0)
    intro hh'
    have ho := Nat.dvd_sub hdv (hh'.trans hdiv)
    rw [show Nat.card E - (Nat.card E - 1) = 1 by have := Nat.card_pos (α := E);omega] at ho
    exact hp'.not_dvd_one ho
  have hpow (u : Fˣ) : (φ u.val) ^ (Nat.card F-1) = 1 := by
    rw [← map_pow,← Nat.card_units,← Units.val_pow_eq_pow_val,pow_card_eq_one',
      Units.val_one,map_one]
  have hq' : 1 < Nat.card F := Finite.one_lt_card
  have h₁ : ¬orderOf x ∣ Nat.card F - 1 := by
    intro hx
    have h := fixed X P Q w hPQ _ hx 0 2
    have h' : z ^ (Nat.card F - 1) = 1 := h.trans (hpow a)
    apply hz
    calc z ^ Nat.card F = z ^ (Nat.card F-1+1) := by rw [Nat.sub_add_cancel (by omega)]
         _ = z := by rw [pow_succ,h',one_mul]
  have h₂ : ¬orderOf x ∣ (Nat.card F+1)*h := by
    intro hx
    have h' : z ^ ((Nat.card F+1)*h) = (φ a.val)^((Nat.card F+1)*h) := fixed X P Q w hPQ _ hx 0 2
    have hz' : (z ^ (Nat.card F+1)) = φ (Algebra.norm F z) := by rw [pow_succ',norm_eq hE]
    have ha : φ a.val ^ (Nat.card F+1) = φ a.val ^ 2 := by
      rw [show Nat.card F+1 = Nat.card F-1+2 by omega,pow_add,hpow,one_mul]
    rw [pow_mul,pow_mul (φ _),hz',ha,← map_pow φ,← map_pow φ,← map_pow φ] at h'
    have hv := φ.injective h'
    have hu := congrArg (· ^ h) hN
    rw [mul_pow,mul_pow,hv,one_pow,← pow_mul] at hu
    have ha' : a.val ^ (4*h) = 1 := by
      rw [← Units.val_pow_eq_pow_val,orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard a).trans
        (by rwa [Nat.card_units])),Units.val_one]
    apply hab
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
    apply mul_left_cancel₀ (pow_ne_zero (3*h) a.ne_zero)
    rw [← pow_add,show 3*h+h=4*h by omega,ha',show 3*h=2*h+h by omega,pow_add,mul_assoc]
    exact hu.symm
  have hm := missing hp hh x hprime h₁ h₂
  let K := AlgebraicClosure E
  let ι := algebraMap E K
  let : CharP E p := charP_of_injective_algebraMap' F p
  let : CharP K p := charP_of_injective_algebraMap' E p
  have ht' : (∏ i, (ι ∘ w) i) = 1 := by simp only [Function.comp_apply,← map_prod,ht,map_one]
  have hw' (i) : (ι ∘ w) i ≠ 0 := (map_ne_zero ι).mpr (hw i)
  apply not_null (ι ∘ w) hw' hprime he hl (hfit (ι.comp φ) _ ht' hw' rfl rfl)
  exact diagonal_extension hq (by rwa [hq]) hs X hm w P Q hPQ ι

/-- In dimension four with prime `p ≥ 5` and `k ≥ 2`, no light weight with exponents below `p ^ k`
is silent over the field of that size. -/
theorem no_light [Fact p.Prime] (hk : 2 ≤ k) (hp : 5 ≤ p) (e : Fin 4 → ℕ)
    (hw : ∀ i, e i < p ^ k) (hl : Light p e) : ¬ Silent p (GaloisField p k) e := by
  intro hs
  have hq := GaloisField.card p k (by omega)
  obtain ⟨D,_,_,_,hD⟩ := field_extension p k (2*2) (by decide)
  have hbad := (obstruction hq (by omega) (by omega) (by decide : 4=2*2) (by decide)
    hD e (by rwa [hq]) hs).2
  obtain ⟨E,_,_,_,hE⟩ := field_extension p k 2 (by decide)
  exact test hp hq hk hE e hw hl hbad hs

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Four

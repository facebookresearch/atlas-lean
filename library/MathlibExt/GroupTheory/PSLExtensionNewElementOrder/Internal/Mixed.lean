/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Odd

/-!
# Elements with one shear

Over a finite field of odd characteristic `p`, take a finite extension of the positive even degree
of the complementary block. A primitive prime `r` for that degree gives a projective element of
order `p * r` with one shear on a plane (`mixed_data`). In even dimension at least four over a
field of size `3 ^ k` with `k ≥ 2`, this excludes a silent weight with exponents below the field
size whose odd-size exponents have even sum but do not split (`three_nonsplit`).
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Spectral

open Module Matrix Flags SplitPower

variable {n b p k r q : ℕ} {F E K : Type} [Field F] [Field E] [Field K]

/-- A left flag after a shear of the two distinguished coordinates. -/
lemma slide (u v : Fin n) (h : u ≠ v) (a c : Fin n → K) (y : K) :
    Pairs.left u v a c * Matrix.transvection u v y =
      Pairs.left u v a (fun i => c i + y * a i) := by
  ext i j
  by_cases hj : j = v
  · subst j; rw [Matrix.mul_transvection_apply_same]
    by_cases hi : i.val % 2 = 0 <;> simp [Pairs.left,h.symm,hi]
  rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj]
  simp [Pairs.left,hj]

private theorem mixed_test [Infinite K] (u v : Fin n) (hu : u.val + 1 = v.val) (hu' : u.val % 2 = 0)
    (hl : ∀ i, i ≤ v) (d : Fin n → K) (hd : Pairs.Paired d) (hdu : d u = 1) (hdv : d v = 1)
    (e : Fin n → ℕ) (he : e v = 0) (m : ℕ)
    (hs : ∀ A B : Matrix (Fin n) (Fin n) K, ∑ j ∈ Finset.range m,
      weight e (A * (Matrix.transvection u v (j : K) * diagonal d ^ j) * B) = 0) :
    ∑ j ∈ Finset.range m, (j : K) ^ (∑ i ∈ Finset.univ.filter (fun i :
      Fin n => i.val % 2 = 0), e i) = 0 := by
  let S := Finset.univ.filter (fun i : Fin n => i.val%2=0)
  let k := ∑ i ∈ S, e i
  have h (c : K) (hc : ∀ j ∈ Finset.range m, c * (1:K) + j ≠ 0) :
      (∑ j ∈ Finset.range m, (1:K) * (c * 1 + j)^k) = 0 := by
    let a : Fin n → K := fun _ => 1
    let f : Fin n → K := fun _ => c-1
    refine (Finset.sum_congr rfl ?_).trans (hs (Pairs.left u v a f) (Pairs.right u v K))
    intro j hj
    rw [← mul_assoc,slide u v (by omega),diagonal_pow,one_mul,weight]
    have hpair : Pairs.Paired (d ^ j) := by
      intro i l hi hl
      rw [Pi.pow_apply,Pi.pow_apply,← mul_pow,hd _ _ hi hl,one_pow]
    have hlin := Pairs.linear_front u v hu hu' a (fun i => f i + j * a i) _ hpair
      (fun _ => c * 1 + j) (by intro i; simp [a,f,hdu,hdv]; ring) (fun _ => hc j hj)
    unfold k S
    rw [← Finset.prod_pow_eq_pow_sum,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    rcases (hl i).eq_or_lt with h | h
    · subst i; simp [he]
    rw [hlin i h]; split <;> simp
  have hh := extract (s := Finset.range m) (fun _ => (1:K)) (fun j => (j:K)) (fun _ => (1:K))
    (fun _ _ => one_ne_zero) (Nat.zero_le k) (by simp) h
  simpa only [pow_zero, one_mul, Nat.sub_zero] using hh

private lemma three_sum [CharP K 3] (h : Even b) (hb : 0 < b) (hr : ¬ 3 ∣ r) :
    (∑ j ∈ Finset.range (3 * r), (j : K) ^ b) ≠ 0 := by
  have ht (i : ℕ) : (∑ j ∈ Finset.range (3*i), (j:K)^b) = (i:K)*(1 + 1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hneg : (2:K) = -1 := by
        apply eq_neg_of_add_eq_zero_left
        have h3 := CharP.cast_eq_zero K 3
        norm_num at h3
        rw [show (2:K)+1 = 3 by norm_num,h3]
      rw [Nat.mul_succ,Finset.sum_range_add,ih, Finset.sum_range_succ,Finset.sum_range_succ,
        Finset.sum_range_one]
      have hz : ((3:ℕ):K) = 0 := CharP.cast_eq_zero K 3
      simp only [Nat.cast_add,Nat.cast_mul,hz,zero_mul,zero_add,Nat.cast_zero,
        zero_pow hb.ne',one_pow, Nat.cast_succ,add_mul,one_mul]
      have hc : (1:K) + 1 = -1 := one_add_one_eq_two.trans hneg
      rw [show ((1:K)+1)^b = 1 from hc.symm ▸ h.neg_one_pow]
  rw [ht r]
  apply mul_ne_zero ((mt (CharP.cast_eq_zero_iff K 3 r).mp hr))
  have h2 : (↑(2:ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K 3 2).mp (by decide)
  rw [one_add_one_eq_two]; exact h2

variable [Algebra F E]

private lemma pencil (β : Basis (Fin n) F (E × F × F)) (z : Eˣ)
    (u v : Fin n) (w : Fin n → E) (hw : w u = 1) (hv : w v = 1)
    (L : Fin n → (E × F × F) →ₗ[F] E)
    (hL : ∀ i t : _, i ≠ u → i ≠ v → L i (z.val * t.1, 0, 0) = w i * L i t)
    (hL₀ : ∀ i t, i ≠ u → i ≠ v → L i t = L i (t.1, 0, 0))
    (hLu : ∀ t, L u t = algebraMap F E t.2.1) (hLv : ∀ t, L v t = algebraMap F E t.2.2)
    (h1 : ∀ i, L i (1, 1, 1) = 1)
    (hi : Function.Injective (Function.update w u 0))
    (T : End F (E × F × F)) (hT : ∀ t, T t = (z.val * t.1, t.2.1 + t.2.2, t.2.2)) :
    ∃ P Q : Matrix (Fin n) (Fin n) E, ∀ m : ℕ,
      P * (algebraMap F E).mapMatrix (LinearMap.toMatrix β β T) ^ m * Q =
        Matrix.transvection u v (m : E) * diagonal w ^ m := by
  classical
  let R := (Algebra.lmul F E z.val).prodMap
    ((0 : End F F).prodMap (1 : End F F))
  have hr (i : Fin n) (t : E × F × F) : L i (R t) = Function.update w u 0 i * L i t := by
    by_cases h : i = u
    · subst i; rw [hLu,Function.update_self,zero_mul]; exact map_zero _
    rw [Function.update_of_ne h]
    by_cases h' : i = v
    · subst i; rw [hLv,hLv,hv,one_mul]; rfl
    rw [hL₀ i (R t) h h']; exact hL i t h h'
  obtain ⟨Q,hQ⟩ := diagonalize_explicit β R (1,1,1) L _ hi h1 hr
  let P := Matrix.of (fun i j => L i (β j))
  have hPQ : P*Q = 1 := by simpa only [pow_zero,mul_one] using hQ 0
  let φ := algebraMap F E
  have hsum (i) (x : E × F × F) : ∑ j, L i (β j) * φ (β.repr x j) = L i x := by
    have he := congrArg (L i) (β.sum_repr x)
    rw [_root_.map_sum] at he
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro j _; rw [_root_.map_smul, Algebra.smul_def, mul_comm]
  have hpow (m : ℕ) (t : E × F × F) :
      (T ^ m) t = (z.val ^ m * t.1,t.2.1+(m:F)*t.2.2,t.2.2) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',mul_apply_eq_comp,ih,hT]; simp [pow_succ',
      mul_assoc,add_mul,add_assoc]
  have hrow (i : Fin n) (hiu : i ≠ u) (t : E × F × F) (m : ℕ) :
      L i ((T^m) t) = w i ^ m * L i t := by
    by_cases hiv : i = v
    · subst i; rw [hLv,hpow,hLv,hv,one_pow,one_mul]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp,hL₀ i (T _) hiu hiv,hT]
      change L i (z.val * ((T^m) t).1,0,0) = _
      rw [hL i _ hiu hiv,ih,pow_succ',mul_assoc]
  refine ⟨P,Q,?_⟩
  intro m
  suffices P * (algebraMap F E).mapMatrix (LinearMap.toMatrix β β T) ^ m =
      Matrix.transvection u v (m:E) * diagonal w ^ m * P by rw [this,mul_assoc _ P,hPQ,mul_one]
  ext i j
  rw [← _root_.map_pow,LinearMap.toMatrix_pow,Matrix.mul_apply,
    mul_assoc (Matrix.transvection _ _ _)]
  refine Eq.trans (Finset.sum_congr rfl ?_) ((hsum i ((T^m) (β j))).trans ?_)
  · intro l _
    change P i l * φ ((LinearMap.toMatrix β β (T ^ m)) l j) = _
    rw [LinearMap.toMatrix_apply]; rfl
  by_cases h : i = u
  · subst i
    rw [hLu,hpow,transvection_mul_apply_same,diagonal_pow,diagonal_mul,diagonal_mul,
        Pi.pow_apply,Pi.pow_apply,hw,hv,one_pow,one_mul,one_mul]
    unfold P; simp only [of_apply,hLu,hLv,_root_.map_add,_root_.map_mul,map_natCast]
  rw [hrow _ h,transvection_mul_apply_of_ne _ _ _ _ h,diagonal_pow,diagonal_mul,Pi.pow_apply]; rfl

private noncomputable def movement (F : Type) [Field F] (E : Type) [Field E] [Algebra F E]
    (z : Eˣ) : End F (E × F × F) := (Algebra.lmul F E z.val).prodMap
      (shear (LinearMap.snd F F F) (1,0))

private lemma movement_apply (z : Eˣ) (x : E × F × F) :
    movement F E z x = (z.val * x.1, x.2.1 + x.2.2, x.2.2) := by
  unfold movement
  change (z.val*x.1,shear (LinearMap.snd F F F) (1,0) x.2) = _
  simp only [Prod.mk.injEq, true_and]
  ext <;> simp [LinearMap.transvection.apply]

private lemma movement_power (z : Eˣ) (x : E × F × F) (m : ℕ) :
    ((movement F E z) ^ m) x = (z.val ^ m * x.1, x.2.1 + (m : F) * x.2.2, x.2.2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',mul_apply_eq_comp,ih,movement_apply]; simp [pow_succ',
    mul_assoc,add_mul,add_assoc]

variable [Finite E] [Finite F] [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] in
private lemma movement_sl (hp : p.Prime) (z : Eˣ) (hz : orderOf z = r)
    (hrp : r ≠ p) (hr : r.Prime) (hN : Algebra.norm F z.val = 1)
    (β : Basis (Fin n) F (E × F × F)) :
    ∃ X : SL(n, F), X.val = LinearMap.toMatrix β β (movement F E z) ∧
      orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) X) = p * r := by
  let T := movement F E z
  have hd : LinearMap.det T = 1 := by
    unfold T movement
    rw [LinearMap.det_prodMap, ← Algebra.norm_apply, hN,one_mul,shear_det _ _ (by simp)]
  let X := toSL β T hd
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  have hf (m : ℕ) (hm : π X ^ m = 1) : T ^ m = 1 := by
    have hZ : X^m ∈ Subgroup.center SL(n, F) := (QuotientGroup.eq_one_iff _).mp (by
      change π (X^m) = 1; rwa [map_pow])
    obtain ⟨c,_,hc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hZ
    have h : T^m = c • (1 : End F (E × F × F)) := by
      apply (LinearMap.toMatrix β β).injective
      rw [← LinearMap.toMatrix_pow,map_smul,LinearMap.toMatrix_one, Matrix.smul_one_eq_diagonal]
      rw [Matrix.SpecialLinearGroup.coe_pow] at hc
      exact hc.symm
    have h' := congrArg (fun f : End F (E × F × F) => (f (0,1,0)).2.1) h
    simp only [T,movement_power, mul_zero,add_zero,LinearMap.smul_apply,one_apply_eq_self,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one] at h'
    rw [h,← h',one_smul]
  refine ⟨X,rfl,Nat.dvd_antisymm ?_ ?_⟩
  · have hT : T ^ (p*r) = 1 := by
      have hz' : z.val ^ r = 1 := by rw [← Units.val_pow_eq_pow_val,← hz,
        pow_orderOf_eq_one,Units.val_one]
      apply LinearMap.ext; intro t
      rw [show T = movement F E z from rfl,movement_power, mul_comm p r,pow_mul,hz',one_pow,
        Nat.cast_mul,CharP.cast_eq_zero F p,mul_zero,zero_mul,one_mul,add_zero]; rfl
    rw [orderOf_dvd_iff_pow_eq_one,← map_pow]
    have hx : X^(p*r) = 1 := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_pow]
      change LinearMap.toMatrix β β T ^ (p*r) = _
      rw [LinearMap.toMatrix_pow,hT,LinearMap.toMatrix_one,Matrix.SpecialLinearGroup.coe_one]
    rw [hx,map_one]
  let m := orderOf (π X)
  have hm := hf m (pow_orderOf_eq_one _)
  have h₁ := DFunLike.congr_fun hm (1,0,1)
  rw [show T = movement F E z from rfl,movement_power,one_apply_eq_self] at h₁
  have hz' : z.val ^ m = 1 := by simpa using congrArg Prod.fst h₁
  have hp' : (m:F) = 0 := by simpa using congrArg (fun x : E × F × F => x.2.1) h₁
  have hzm : z^m = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz')
  have hc : p.Coprime r := hp.coprime_iff_not_dvd.mpr
    (fun h => hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm)
  exact hc.mul_dvd_of_dvd_of_dvd ((CharP.cast_eq_zero_iff F p m).mp hp')
    (hz ▸ orderOf_dvd_of_pow_eq_one hzm)

private lemma movement_basis (z : Eˣ) (u v : Fin n) (huv : u ≠ v) (idx : Fin n → ℕ)
    (β : Basis (Fin n) F (E × F × F)) (w : Fin n → E) (hu : w u = 1) (hv : w v = 1)
    (hw : ∀ i, i ≠ u → i ≠ v → w i = z.val ^ Nat.card F ^ idx i)
    (hi : Function.Injective (Function.update w u 0)) :
    ∃ P Q : Matrix (Fin n) (Fin n) E, ∀ m : ℕ,
      P * (algebraMap F E).mapMatrix (LinearMap.toMatrix β β (movement F E z)) ^ m * Q =
        Matrix.transvection u v (m : E) * diagonal w ^ m := by
  classical
  let _ := Fintype.ofFinite F
  let fr := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  let g := LinearMap.snd F E (F × F)
  let L (i : Fin n) : (E × F × F) →ₗ[F] E :=
    if i = u then (Algebra.linearMap F E).comp ((LinearMap.fst F F F).comp g)
    else if i = v then (Algebra.linearMap F E).comp ((LinearMap.snd F F F).comp g)
    else (fr ^ idx i).toLinearMap.comp (LinearMap.fst F E (F × F))
  refine pencil β z u v w hu hv L ?_ ?_ ?_ ?_ ?_ hi _ (movement_apply z)
  · intro i t hiu hiv
    have hφ : (fr ^ idx i) z.val = z.val ^ Nat.card F ^ idx i := by
      rw [AlgEquiv.coe_pow]
      simp only [fr, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
        pow_iterate,Nat.card_eq_fintype_card]
    unfold L; rw [ite_eq_right hiu,ite_eq_right hiv]
    change (fr ^ idx i) (z.val*t.1) = _ * (fr ^ idx i) t.1
    rw [map_mul,hφ,hw i hiu hiv]
  · intro i t hiu hiv; unfold L; rw [ite_eq_right hiu,ite_eq_right hiv]; rfl
  · intro t; unfold L; rw [ite_eq_left rfl]; rfl
  · intro t; unfold L; rw [ite_eq_right huv.symm,ite_eq_left rfl]; rfl
  intro i; unfold L; split_ifs <;> simp [g]

omit [Finite E] [Finite F] [Algebra F E] [Fact p.Prime] [CharP F p] in
private lemma blocked_shape (z : Eˣ) (hz : orderOf z = r) (hr : r.Prime) (hc : q.Coprime r)
    (hplus : r ∣ q ^ b + 1) (hm : ∀ i, 0 < i → i < 2 * b → ¬ r ∣ q ^ i - 1)
    (hn : n = 2 * b + 2) (u : Fin n) (hu : u.val = 2 * b) :
    let w (i : Fin n) := if i.val < 2 * b then z.val ^ q ^ position b i else 1
    Function.Injective (Function.update w u 0) ∧ Pairs.Paired w := by
  intro w
  have hne (i : ℕ) : z.val ^ q^i ≠ 1 := by
    intro he
    have he' : z ^ q^i = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact he)
    have ho : orderOf (z ^ (q^i)) = r := (Nat.Coprime.orderOf_pow (by
      rw [hz]; exact hc.symm.pow_right _)).trans hz
    rw [he', orderOf_one] at ho
    exact hr.ne_one ho.symm
  have hnw (i : Fin n) : w i ≠ 0 := by
    unfold w; split
    · exact pow_ne_zero _ z.ne_zero
    · exact one_ne_zero
  constructor
  · intro i j h
    by_cases hi : i = u
    · subst i; by_contra hj; rw [Function.update_self,Function.update_of_ne (Ne.symm hj)] at h
      exact hnw _ h.symm
    rw [Function.update_of_ne hi] at h
    by_cases hj : j = u
    · subst j; rw [Function.update_self] at h; exact (hnw _ h).elim
    rw [Function.update_of_ne hj] at h
    unfold w at h
    split_ifs at h with hi' hj' hj'
    · exact pos_inj i j hi' hj' (powers_injective z hz hc hm (pos_lt i hi') (pos_lt j hj') h)
    · exact (hne _ h).elim
    · exact (hne _ h.symm).elim
    omega
  intro i j hi ha
  unfold w
  by_cases h : j.val < 2*b
  · rw [ite_eq_left (show i.val < 2*b by omega),ite_eq_left h,pos_pair i j hi ha,
    ← pow_add,pow_add q]
    have hz₀ : z ^ (q^b+1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hz]; exact hplus)
    have hz₁ : z.val ^ (q^b+1) = 1 := by rw [← Units.val_pow_eq_pow_val,hz₀,Units.val_one]
    rw [show q ^ position b i + q ^ position b i * q^b = (q^b + 1) * q ^ position b i by ring,
      pow_mul,hz₁,one_pow]
  rw [ite_eq_right (show ¬ i.val < 2*b by omega),ite_eq_right h,one_mul]

/-- For an odd prime `p`, `k > 0` and `b > 0`, a degree-`2 * b` extension of `𝔽_(p^k)` and a
primitive prime `r` for that degree give a projective element of order `p * r` in dimension `2 * b +
2` with a shear and a paired diagonal part over the extension. -/
lemma mixed_data (hq : Nat.card F = p ^ k) (hk : 0 < k) (hp : p ≠ 2)
    (hn : n = 2 * b + 2) (hb : 0 < b) (hE : finrank F E = 2 * b)
    (hr : r.Prime) (hrd : r ∣ Nat.card F ^ (2 * b) - 1)
    (hprim : ∀ i, 0 < i → i < 2 * b → ¬ r ∣ Nat.card F ^ i - 1) :
    ∃ (u v : Fin n) (X : SL(n, F)) (w : Fin n → E) (P Q : Matrix (Fin n) (Fin n) E),
      u.val = 2 * b ∧ v.val = 2 * b + 1 ∧ Pairs.Paired w ∧ w u = 1 ∧ w v = 1 ∧
      orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) X) = p * r ∧ X ^ (p * r) = 1 ∧
      Missing p (QuotientGroup.mk' (Subgroup.center SL(n, F)) X) ∧
      ∀ m : ℕ, P * (algebraMap F E).mapMatrix X.val ^ m * Q =
        Matrix.transvection u v (m : E) * diagonal w ^ m := by
  classical
  have hp' := (Fact.out : p.Prime)
  have hp2 : 2 < p := lt_of_le_of_ne hp'.two_le hp.symm
  have hq' : 2 < Nat.card F := by rw [hq]; exact hp2.trans_le (Nat.le_self_pow hk.ne' p)
  have hqp : p ∣ Nat.card F := hq.symm ▸ dvd_pow_self p hk.ne'
  obtain ⟨hrq,hrp,hpq,hc⟩ := primitive_info (by omega : 1 < Nat.card F) (by omega : 1 < 2*b)
    hr hp' hqp hrd hprim
  have hplus := plus_dvd (by omega : 1 < Nat.card F) hb hr hrd hprim
  rw [← Nat.card_units] at hrq hpq
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have hdiv : r ∣ orderOf a := by
    rw [ha,Nat.card_units,Module.natCard_eq_pow_finrank (K := F) (V := E),hE]; exact hrd
  let z := a ^ (orderOf a / r)
  have hz : orderOf z = r := orderOf_pow_orderOf_div (orderOf_pos a).ne' hdiv
  let β := Module.finBasisOfFinrankEq F (E × F × F) (n := n)
    (by rw [finrank_prod,finrank_prod,finrank_self,hE,hn])
  let u : Fin n := ⟨2*b,by omega⟩
  let v : Fin n := ⟨2*b+1,by omega⟩
  have hu : u.val = 2*b := rfl
  have hv : v.val = 2*b+1 := rfl
  let w (i : Fin n) := if i.val < 2*b then z.val ^ Nat.card F ^ position b i else 1
  obtain ⟨hi,hpair⟩ := blocked_shape z hz hr hc hplus hprim hn u hu
  obtain ⟨X,hX,hπ⟩ := movement_sl hp' z hz hrp hr (norm_one z hz hr hrq) β
  have hw₁ : w u = 1 := ite_eq_right (by omega)
  have hw₂ : w v = 1 := ite_eq_right (by omega)
  obtain ⟨P,Q,hPQ⟩ := movement_basis z u v (by omega) (position b) β w hw₁ hw₂
    (fun i hiu hiv => ite_eq_left (by omega)) hi
  have hmiss := wide_degree_missing (j := 1) (p := p) (by omega : 0 < n)
    (Or.inr (by rw [pow_one];omega : n < 2*b + p^1)) (by rw [pow_one];omega) hr hrp hrq hpq (a := 0)
    (by simpa using hprim) (QuotientGroup.mk' (Subgroup.center SL(n, F)) X) (by simpa using hπ)
  refine ⟨u,v,X,w,P,Q,hu,hv,hpair,hw₁,hw₂,hπ,?_,hmiss,by rw [hX];exact hPQ⟩
  have ht : (movement F E z) ^ (p*r) = 1 := by
    have hz' : z.val ^ r = 1 := by rw [← Units.val_pow_eq_pow_val,← hz,
      pow_orderOf_eq_one,Units.val_one]
    apply LinearMap.ext; intro t
    rw [movement_power, mul_comm p r,pow_mul,hz',one_pow,Nat.cast_mul,CharP.cast_eq_zero F p,
      mul_zero,zero_mul,one_mul,add_zero]; rfl
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow,hX,LinearMap.toMatrix_pow,ht,LinearMap.toMatrix_one,
    Matrix.SpecialLinearGroup.coe_one]

omit [Finite E] [CharP F p] in
/-- For a silent weight with exponents below the field size `p ^ k` and an element of projective
order `p * r` satisfying `Missing p`, transport the norm sum via the given decomposition of all
powers to an infinite extension of the splitting field of characteristic `p`. -/
lemma mixed_relation (hq : Nat.card F = p ^ k) (u v : Fin n) (X : SL(n, F)) (w : Fin n → E)
    (P Q : Matrix (Fin n) (Fin n) E) (hπ : orderOf (QuotientGroup.mk'
      (Subgroup.center SL(n, F)) X) = p * r)
    (hmiss : Missing p (QuotientGroup.mk' (Subgroup.center SL(n, F)) X))
    (hPQ : ∀ m : ℕ, P * (algebraMap F E).mapMatrix X.val ^ m * Q =
       Matrix.transvection u v (m : E) * diagonal w ^ m)
    (e : Fin n → ℕ) (he : ∀ i, e i < Nat.card F) (hs : Silent p F e)
    [CharP K p] [Infinite K] (ι : E →+* K) (A B : Matrix (Fin n) (Fin n) K) :
    ∑ j ∈ Finset.range (p * r), weight e (A * (Matrix.transvection u v (j : K) *
      diagonal (ι ∘ w) ^ j) * B) = 0 := by
  let φ := ι.comp (algebraMap F E)
  have h := Jet.extend_silent hq φ he hs X hmiss (A*ι.mapMatrix P) (ι.mapMatrix Q*B)
  rw [hπ] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro j _
  have ht : Matrix.transvection u v (j:K) = ι.mapMatrix (Matrix.transvection u v (j:E)) := by
    ext i k
    change _ = ι (Matrix.transvection u v (j:E) i k)
    simp [Matrix.transvection,Matrix.one_apply,Matrix.single_apply,apply_ite ι]
  have hd' : diagonal (ι ∘ w) = ι.mapMatrix (diagonal w) := by
    ext i k; change _ = ι (diagonal w i k); simp [diagonal_apply,apply_ite ι]
  rw [ht,hd',← map_pow,← _root_.map_mul,← hPQ]
  simp only [_root_.map_mul,_root_.map_pow,mul_assoc]; rfl

private lemma mixed_obstruction (hq : Nat.card F = p ^ k) (hk : 0 < k) (hp : p ≠ 2)
    (hn : n = 2 * b + 2) (hb : 0 < b) (hE : finrank F E = 2 * b)
    (hr : r.Prime) (hrd : r ∣ Nat.card F ^ (2 * b) - 1)
    (hprim : ∀ i, 0 < i → i < 2 * b → ¬ r ∣ Nat.card F ^ i - 1)
    (e : Fin n → ℕ) (he : ∀ i, e i < Nat.card F) (hs : Silent p F e) :
    (∑ j ∈ Finset.range (p * r), (j : AlgebraicClosure E) ^ (∑ i ∈ oddCuts n, e i)) = 0 := by
  classical
  let K := AlgebraicClosure E
  let ι := algebraMap E K
  let : CharP E p := charP_of_injective_algebraMap' F p
  let : CharP K p := charP_of_injective_algebraMap' E p
  have hq' := Finite.one_lt_card (α := F)
  obtain ⟨u,v,X,w,P,Q,hu,hv,hpair,hw₁,hw₂,hπ,_,hmiss,hPQ⟩ :=
    mixed_data hq hk hp hn hb hE hr hrd hprim
  let e' := Function.update e v 0
  have he' (i) : e' i < Nat.card F := by
    by_cases h : i = v
    · subst i; simp only [e',Function.update_self]; omega
    rw [show e' i = e i from Function.update_of_ne h _ _]; exact he i
  have hs' := erase_last hs v (by intro i; omega)
  have hsum : (∑ i ∈ oddCuts n, e i) = ∑ i ∈ oddCuts n, e' i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (Finset.mem_filter.mp hi).2
    exact (Function.update_of_ne (show i ≠ v by omega) _ _).symm
  rw [hsum]
  have hd : Pairs.Paired (ι ∘ w) := by
    intro i j hii hij; rw [Function.comp_apply,Function.comp_apply,
      ← map_mul,hpair _ _ hii hij,map_one]
  apply mixed_test u v (by omega) (by omega) (by intro i;omega) (ι ∘ w) hd
    (by simp [hw₁]) (by simp [hw₂]) e' (Function.update_self _ _ _) (p*r)
  exact mixed_relation hq u v X w P Q hπ hmiss hPQ e' he' hs' ι

omit [Finite E] [Finite F] [Algebra F E] [Fact p.Prime] [CharP F p] in
private lemma three_primitive (hk : 2 ≤ k) (hd : 2 ≤ b) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (3 ^ k) ^ b - 1 ∧ ∀ i, 0 < i → i < b → ¬ r ∣ (3 ^ k) ^ i - 1 := by
  have hq : 9 ≤ 3^k := Nat.pow_le_pow_right (by decide : 0 < 3) hk
  have hmod (i : ℕ) : 3^i % 8 = 1 ∨ 3^i % 8 = 3 := by
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ,Nat.mul_mod]; rcases ih with hi | hi <;> rw [hi] <;> decide
  have he : ¬MetaMathlibExt.IsBangZsigmondyExceptional (3^k) 1 b := by
    rintro (⟨h,_,_⟩|⟨_,m,hm⟩)
    · omega
    have hm' : 3 ≤ m := by
      by_contra! hlt
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ 2 by omega)
      omega
    have h8 : 8 ∣ (3^k+1) := hm.symm ▸ (pow_dvd_pow 2 hm' : 2^3 ∣ 2^m)
    have := hmod k
    omega
  obtain ⟨r,hr,_,_,hrd,hprim⟩ := MetaMathlibExt.bangZsigmondy_exists_primitivePrimeDivisor
    (by decide : 0 < 1) (by omega : 1 < 3^k) (Nat.coprime_one_right _) hd he
  have hc (i : ℕ) : ((↑(3^k:ℕ) : ℤ)^i - (↑(1:ℕ):ℤ)^i) = (((3^k)^i-1 : ℕ) : ℤ) := by
    have hq' : 0 < (3:ℕ)^k := by omega
    rw [Nat.cast_sub (show 1 ≤ (3^k)^i from pow_pos hq' i), Nat.cast_one, one_pow]
    simp only [Nat.cast_pow]
  dsimp only at hprim hrd
  refine ⟨r,hr,?_,?_⟩
  · rw [hc] at hrd; exact_mod_cast hrd
  intro i hi hlt h
  apply hprim i hi hlt
  rw [hc]; exact_mod_cast h

/-- Over `𝔽_(3^k)` with `k ≥ 2` and even `n ≥ 4`, a weight with exponents below the field size whose
odd-cut exponents have even sum but no split cannot be silent. -/
theorem three_nonsplit (hn : 4 ≤ n) (hk : 2 ≤ k) (he : Even n) (e : Fin n → ℕ)
    (hw : ∀ i, e i < 3 ^ k) (hpar : Even (∑ i ∈ oddCuts n, e i))
    (hbad : ¬ CanSplit 3 (oddCuts n) e) : ¬ Silent 3 (GaloisField 3 k) e := by
  intro hs
  have hpos : 0 < ∑ i ∈ oddCuts n, e i := by
    by_contra! hz
    apply hbad
    refine ⟨fun _ => 0,fun i _ => ⟨Nat.zero_le _,by simp⟩,?_⟩
    simp only [Finset.sum_const_zero,Nat.sub_zero]; omega
  obtain ⟨l,hl⟩ := he
  let b := l - 1
  have hnb : n = 2*b+2 := by unfold b; omega
  have hb : 0 < b := by omega
  let F := GaloisField 3 k
  have hq : Nat.card F = 3^k := GaloisField.card 3 k (by omega)
  obtain ⟨E,_,_,_,hE⟩ := field_extension 3 k (2*b) (by omega)
  obtain ⟨r,hr,hrd,hprim⟩ := three_primitive hk (by omega : 2 ≤ 2*b)
  rw [← hq] at hrd hprim hw
  let : CharP E 3 := charP_of_injective_algebraMap' F 3
  have hpr : ¬ 3 ∣ r := by
    intro h
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr).mp h
    have hd : 3 ∣ Nat.card F := by rw [hq]; exact dvd_pow_self _ (by omega)
    exact (primitive_info (by rw [hq]; exact Nat.one_lt_pow (by omega) (by decide))
      (by omega : 1 < 2*b) hr (by decide : Nat.Prime 3) hd hrd hprim).2.1 heq.symm
  exact three_sum hpar hpos hpr (mixed_obstruction hq (by omega)
    (by decide) hnb hb hE hr hrd hprim e hw hs)

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Spectral

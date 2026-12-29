/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Paired
public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Spectral
public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.SplitPower

/-!
# Odd dimension, and obstructions in even dimension

Use a finite extension of degree `n - 1` in odd dimension and of degree `n` in even dimension. In
odd dimension at least five over a finite field of size `q > 2`, a primitive prime for the
hyperplane dimension supplies the norm test at the characteristic (`odd_test`). In even dimension
at least four and odd characteristic, a silent weight with exponents below `q` has an even sum of
exponents at the odd-size cuts, but those exponents do not split (`obstruction`).
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Spectral

open Module Matrix Flags

variable {n b p k r q : ℕ} {F E : Type} [Field F] [Field E]

/-- Position of a conjugate in the ordering by reciprocal pairs. -/
def position (b : ℕ) (i : Fin n) :=
  if i.val % 2 = 0 then i.val / 2 else i.val / 2 + b

/-- Conjugate positions lie in the prescribed block. -/
lemma pos_lt (i : Fin n) (hi : i.val < 2 * b) : position b i < 2 * b := by
  unfold position; split <;> omega

/-- Conjugate positions are distinct in the block. -/
lemma pos_inj (i j : Fin n) (hi : i.val < 2 * b) (hj : j.val < 2 * b)
    (he : position b i = position b j) : i = j := by
  unfold position at he; split_ifs at he <;> omega

/-- Two members of a pair have conjugate positions a half-period apart. -/
lemma pos_pair (i j : Fin n) (h : i.val % 2 = 0) (ha : j.val = i.val + 1) :
    position b j = position b i + b := by
  unfold position; split_ifs <;> omega

/-- A primitive prime divisor in even degree divides the sum at half the degree. -/
lemma plus_dvd (hq : 1 < q) (hb : 0 < b) (hr : r.Prime) (h : r ∣ q ^ (2 * b) - 1)
    (hm : ∀ i, 0 < i → i < 2 * b → ¬ r ∣ q ^ i - 1) : r ∣ q ^ b + 1 := by
  have he : q^(2*b)-1 = (q^b-1)*(q^b+1) := by
    have hp : 0 < q^b := pow_pos (by omega) _
    rw [mul_comm 2, pow_mul, sq, Nat.sub_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  rw [he] at h
  exact (hr.dvd_mul.mp h).resolve_left (hm b hb (by omega))

private lemma eigen_pairs (z : Eˣ) (hz : orderOf z = r) (hr : r.Prime) (hc : q.Coprime r)
    (hplus : r ∣ q ^ b + 1) (hm : ∀ i, 0 < i → i < 2 * b → ¬ r ∣ q ^ i - 1)
    (hn : n = 2 * b + 1) (l : Fin n) (hl : l.val = 2 * b) :
    let w (i : Fin n) := if i = l then (1 : E) else z.val ^ q ^ position b i
    Function.Injective w ∧ Pairs.Paired w := by
  intro w
  have hne (i : ℕ) : z.val ^ q^i ≠ 1 := by
    intro he
    have he' : z ^ q^i = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact he)
    have ho : orderOf (z ^ (q^i)) = r := (Nat.Coprime.orderOf_pow (by
      rw [hz]; exact hc.symm.pow_right _)).trans hz
    rw [he', orderOf_one] at ho
    exact hr.ne_one ho.symm
  constructor
  · intro i j hij
    unfold w at hij
    split_ifs at hij with hi hj hj
    · exact hi.trans hj.symm
    · exact (hne _ hij.symm).elim
    · exact (hne _ hij).elim
    apply pos_inj (b := b) i j (by omega) (by omega)
    exact powers_injective z hz hc hm (pos_lt i (by omega)) (pos_lt j (by omega)) hij
  intro i j hi ha
  have hil : i ≠ l := by omega
  have hjl : j ≠ l := by omega
  unfold w
  rw [ite_eq_right hil,ite_eq_right hjl,pos_pair i j hi ha,← pow_add,pow_add q]
  have hv : z ^ (q^b+1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hz]; exact hplus)
  have hv' : z.val ^ (q^b+1) = 1 := by rw [← Units.val_pow_eq_pow_val,hv,Units.val_one]
  rw [show q ^ position b i + q ^ position b i * q^b = (q^b + 1) * q ^ position b i by ring,
    pow_mul,hv',one_pow]

variable [Finite F] [Finite E] [Algebra F E]

omit [Finite F] [Finite E] in
/-- An element of prime order not dividing the base field's unit order has norm one. -/
lemma norm_one (z : Eˣ) (hz : orderOf z = r) (hr : r.Prime) (hc : ¬ r ∣ Nat.card Fˣ) :
    Algebra.norm F z.val = 1 := by
  let a := Units.map (Algebra.norm F : E →* F) z
  have ha : a ^ r = 1 := by
    unfold a; rw [← map_pow,← hz,pow_orderOf_eq_one,map_one]
  have he : a = 1 := (pow_eq_one_iff_of_coprime (hr.coprime_iff_not_dvd.mpr hc)).mp
    ⟨ha,pow_card_eq_one'⟩
  exact congrArg Units.val he

private lemma diag_block (z : Eˣ) (hN : Algebra.norm F z.val = 1) (l : Fin n)
    (idx : Fin n → ℕ) (b : Basis (Fin n) F (E × F))
    (w : Fin n → E) (hw : ∀ i, w i = if i = l then 1 else z.val ^ Nat.card F ^ idx i)
    (hi : Function.Injective w) :
    ∃ P Q : Matrix (Fin n) (Fin n) E, ∀ m : ℕ,
      P * (algebraMap F E).mapMatrix (torusSL b z).val ^ m * Q = diagonal w ^ m := by
  classical
  let _ := Fintype.ofFinite F
  let fr := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  let L (i : Fin n) : (E × F) →ₗ[F] E := if i = l then
    (Algebra.linearMap F E).comp (LinearMap.snd F E F)
    else (fr ^ idx i).toLinearMap.comp (LinearMap.fst F E F)
  apply diagonalize b (block F E z) (1,1) L w hi
  · intro i; unfold L; split <;> simp
  intro i u
  have hφ : (fr ^ idx i) z.val = z.val ^ Nat.card F ^ idx i := by
    rw [AlgEquiv.coe_pow]
    simp only [fr, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,pow_iterate,
      Nat.card_eq_fintype_card]
  rw [hw,block_apply,hN,inv_one,one_mul]
  unfold L; split_ifs
  · simp
  change (fr ^ idx i) (z.val * u.1) = _ * (fr ^ idx i) u.1
  rw [_root_.map_mul,hφ]

omit [Finite F] in
private lemma project_prime (X : SL(n, F)) (hX : orderOf X = r) (hr : r.Prime)
    (hc : ¬ r ∣ Nat.card Fˣ) : orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) X) = r := by
  have : Fact r.Prime := ⟨hr⟩
  apply orderOf_eq_prime
  · rw [← map_pow, ← hX, pow_orderOf_eq_one, map_one]
  intro he
  have hZ : X ∈ Subgroup.center SL(n, F) := (QuotientGroup.eq_one_iff _).mp he
  apply hc
  rw [← hX,orderOf_dvd_iff_pow_eq_one]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow,
    Matrix.SpecialLinearGroup.eq_scalar_center_equiv_rootsOfUnity ⟨_,hZ⟩,
    ← map_pow,← Units.val_pow_eq_pow_val,pow_card_eq_one',Units.val_one,map_one,
    Matrix.SpecialLinearGroup.coe_one]

/-- The norm test at the characteristic for odd `n ≥ 5` over a finite field of size `p ^ k > 2` with
`p` prime and `k > 0`, using a degree-`n - 1` extension. -/
theorem odd_test [Fact p.Prime] [CharP F p] (hq : Nat.card F = p ^ k) (hk : 0 < k)
    (hq' : 2 < Nat.card F) (hn : n = 2 * b + 1) (hb : 2 ≤ b) (hE : finrank F E = 2 * b) :
    NormTest (PSL(n, F)) p := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨r,hr,hrd,hprim⟩ := primitive hq' (by omega : 3 ≤ 2*b)
  have hqp : p ∣ Nat.card F := hq.symm ▸ dvd_pow_self p hk.ne'
  obtain ⟨hrq,hrp,hpq,hc⟩ := primitive_info (by omega : 1 < Nat.card F) (by omega : 1 < 2*b)
    hr (Fact.out : p.Prime) hqp hrd hprim
  have hplus := plus_dvd (by omega : 1 < Nat.card F) (by omega : 0 < b) hr hrd hprim
  rw [← Nat.card_units] at hrq hpq
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have hdiv : r ∣ orderOf a := by
    rw [ha,Nat.card_units,Module.natCard_eq_pow_finrank (K := F) (V := E),hE]; exact hrd
  let z := a ^ (orderOf a / r)
  have hz : orderOf z = r := orderOf_pow_orderOf_div (orderOf_pos a).ne' hdiv
  let β := Module.finBasisOfFinrankEq F (E × F) (n := n) (by rw [finrank_prod,finrank_self,hE,hn])
  let X := torusSL β z
  have hX : orderOf X = r := (orderOf_injective _ (slRep_inj β _ _ block_inj) z).trans hz
  have hπ := project_prime X hX hr hrq
  have hmiss := full_degree_missing (j := 0) (p := p) (by omega : 0 < n) (by omega : n < 2*b+2*b)
    (by rw [pow_zero]; exact hn.le) hr hrp hrq hpq (a :=
      0) (by simpa using hprim) (QuotientGroup.mk' (Subgroup.center SL(n, F)) X)
    (by simpa using hπ)
  let l : Fin n := ⟨2*b,by omega⟩
  let w (i : Fin n) := if i = l then (1:E) else z.val ^ Nat.card F ^ position b i
  obtain ⟨hi,hpair⟩ := eigen_pairs z hz hr hc hplus hprim hn l rfl
  obtain ⟨P,Q,hPQ⟩ := diag_block z (norm_one z hz hr hrq) l (position b) β w (fun _ => rfl) hi
  apply norm_of_weights hk hq
  intro e he hs
  have hv := diagonal_silent hq he hs X hmiss w P Q hPQ (Pairs.first l E) (Pairs.second l E)
  have hflat (m i) := Pairs.flat l (by change (2*b)%2=0; omega)
    (by intro i; change i.val ≤ 2*b; omega)
    w (by simp [w]) hpair m i
  simp only [weight, hflat, one_pow, Finset.prod_const_one, hπ, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hv
  let : CharP E p := charP_of_injective_algebraMap' F p
  exact hrp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hr).mp
    ((CharP.cast_eq_zero_iff E p r).mp hv)).symm

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Spectral

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Spectral

open Module Matrix Flags SplitPower

variable {n b p k r q : ℕ} {F E K : Type} [Field F] [Field E] [Field K]

/-- The cuts whose principal minors have odd size. -/
def oddCuts (n : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val % 2 = 0

private lemma even_pairs (z : Eˣ) (hz : orderOf z = r) (hc : q.Coprime r)
    (hplus : r ∣ q ^ b + 1) (hm : ∀ i, 0 < i → i < 2 * b → ¬ r ∣ q ^ i - 1)
    (hn : n = 2 * b) :
    let w (i : Fin n) := z.val ^ q ^ position b i
    Function.Injective w ∧ Pairs.Paired w := by
  intro w
  constructor
  · intro i j hij
    apply pos_inj (b := b) i j (by omega) (by omega)
    exact powers_injective z hz hc hm (pos_lt i (by omega)) (pos_lt j (by omega)) hij
  intro i j hi ha
  unfold w
  rw [pos_pair i j hi ha,← pow_add,pow_add q]
  have hv : z ^ (q^b+1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hz]; exact hplus)
  have hv' : z.val ^ (q^b+1) = 1 := by rw [← Units.val_pow_eq_pow_val,hv,Units.val_one]
  rw [show q ^ position b i + q ^ position b i * q^b = (q^b + 1) * q ^ position b i by ring,
    pow_mul,hv',one_pow]

private lemma front_neg (i : Fin n) : front i (-1 : Matrix (Fin n) (Fin n) F) =
    if i.val % 2 = 0 then (-1 : F) else 1 := by
  have hc : Fintype.card (Set.Iic i) = i.val+1 := by rw [Fintype.card_Iic,Fin.card_Iic]
  have hx : front i (-1 : Matrix (Fin n) (Fin n) F) =
      (-1:F) ^ Fintype.card (Set.Iic i) * front i (1 : Matrix (Fin n) (Fin n) F) := by
    rw [front_eq, front_eq]
    exact Matrix.det_neg _
  rw [hx,front_one,mul_one,hc]
  split_ifs with h
  · have he : ¬ Even (i.val + 1) := by
      rw [Nat.even_add_one, not_not]; exact Nat.even_iff.mpr h
    exact (Nat.not_even_iff_odd.mp he).neg_one_pow
  exact (Nat.even_add_one.mpr (mt Nat.even_iff.mp h)).neg_one_pow

private lemma force_parity [Fact p.Prime] [CharP F p] (hp : p ≠ 2) (hn : Even n)
    {e : Fin n → ℕ} (h : Silent p F e) (x : SL(n, F)) (hx : x ^ r = 1) (hr : Odd r)
    (ho : orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) x) = r)
    (hm : Missing p (QuotientGroup.mk' (Subgroup.center SL(n, F)) x)) :
      Even (∑ i ∈ oddCuts n, e i) := by
  let z : SL(n, F) := ⟨-1,by rw [Matrix.det_neg, Matrix.det_one,
    Fintype.card_fin, hn.neg_one_pow,mul_one]⟩
  have hc (a : SL(n, F)) : a * z = z * a := by
    apply Subtype.ext
    change a.val * (-1) = -1 * a.val
    simp
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  have hz : π z = 1 := (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_center_iff.mpr hc)
  let y := x*z
  have hy : π y = π x := by rw [show y = x*z from rfl, map_mul,hz,mul_one]
  have hy' : y^r = z := by
    rw [show y = x*z from rfl, (show Commute x z from hc _).mul_pow, hx,one_mul]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow]; exact hr.neg_one_pow
  have hmy : Missing p (π y) := by rwa [hy]
  have h₀ := h y hmy 1 1
  have h₁ := h y hmy 1 y
  change (∑ i ∈ Finset.range (orderOf (π y)), _) = 0 at h₀ h₁
  have ho' : orderOf (π x) = r := ho
  simp only [one_mul,mul_one,hy,ho',← pow_succ] at h₀ h₁
  have hs := Finset.sum_range_succ' (fun i => weight e (y^i).val) r
  rw [Finset.sum_range_succ,pow_zero,hy',h₀,h₁,zero_add,zero_add] at hs
  have ht : (-1:F) ^ (∑ i ∈ oddCuts n, e i) = 1 := by
    change weight e (-1 : Matrix (Fin n) (Fin n) F) = weight e (1 : Matrix (Fin n) (Fin n) F) at hs
    rw [← Finset.prod_pow_eq_pow_sum,oddCuts,Finset.prod_filter]
    simpa only [weight,front_neg,front_one,one_pow,ite_pow,Finset.prod_const_one] using hs
  by_contra he
  rw [(Nat.not_even_iff_odd.mp he).neg_one_pow] at ht
  have hx : (2:F) = 0 := by rw [one_add_one_eq_two.symm, ← neg_eq_iff_add_eq_zero]; exact ht
  have hp' := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using hx)
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hp')

/-- Dropping the exponent of the full determinant preserves silence. -/
lemma erase_last {e : Fin n → ℕ} (hs : Silent p F e) (v : Fin n) (hv : ∀ i, i ≤ v) :
    Silent p F (Function.update e v 0) := by
  have he (A : SL(n, F)) : weight (Function.update e v 0) A.val = weight e A.val := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = v
    · subst i; simp [front_last A v hv]
    rw [Function.update_of_ne hi]
  intro x hx a b
  simpa only [he] using (hs x hx a b)

private lemma split_detect [Infinite K] [CharP K p]
    (hn : n = 2 * b) (hb : 2 ≤ b) (hr : ¬ p ∣ r) (d : Fin n → K) (hd : Pairs.Paired d)
    (e : Fin n → ℕ) (hzero : ∀ i : Fin n, i.val + 1 = n → e i = 0)
    (hc : CanSplit p (oddCuts n) e)
    (hs : ∀ A B : Matrix (Fin n) (Fin n) K, ∑ j ∈ Finset.range r,
        weight e (A * diagonal d ^ j * B) = 0) : False := by
  classical
  let u : Fin n := ⟨n-2,by omega⟩
  let v : Fin n := ⟨n-1,by omega⟩
  have hu : u.val = n-2 := rfl
  have hv : v.val = n-1 := rfl
  have huv : u.val + 1 = v.val := by omega
  have hu' : u.val%2 = 0 := by omega
  have hpair := hd u v hu' huv.symm
  have hU : d u ≠ 0 := left_ne_zero_of_mul_eq_one hpair
  have hV : d v ≠ 0 := right_ne_zero_of_mul_eq_one hpair
  let I := Finset.range r
  let S := oddCuts n
  let U (j : ℕ) := d u ^ j
  let V (j : ℕ) := d v ^ j
  have hA (a : Fin n → K) (ha : ∀ i ∈ S, ∀ j ∈ I, a i * U j + V j ≠ 0) :
      ∑ j ∈ I, (1:K) * ∏ i ∈ S, (a i * U j + V j) ^ e i = 0 := by
    let a' (i : Fin n) := if i.val%2 = 0 then a i else 0
    refine (Finset.sum_congr rfl ?_).trans (hs (Pairs.left u v a' 1) (Pairs.right u v K))
    intro j hj
    have hpow : Pairs.Paired (d ^ j) := by
      intro i l hi hl
      rw [Pi.pow_apply,Pi.pow_apply, ← mul_pow,hd i l hi hl,one_pow]
    let f (i : Fin n) := a' i * U j + V j
    have hf (i) : f i ≠ 0 := by
      unfold f a'; split_ifs with h
      · exact ha i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩) _ hj
      rw [zero_mul,zero_add]; exact pow_ne_zero _ hV
    have hfront := Pairs.linear_front u v huv hu' a' (1 : Fin n → K) (d^j) hpow f
      (fun i => by simp [f,U,V]) hf
    unfold S
    rw [one_mul,diagonal_pow,weight,oddCuts,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    rcases (show i ≤ v by omega).eq_or_lt with h | h
    · subst i; simp [hzero v (by omega)]
    rw [hfront i h]
    by_cases hi : i.val%2 = 0 <;> simp [f,a',hi]
  obtain ⟨m,hm,hme⟩ := hc
  have h := many (p := p) U V (fun j (_ : j ∈ I) => pow_ne_zero _ hU)
    e m S hm (fun _ => 1) hA
  have hc' (j : ℕ) : ∏ i ∈ S, (U j ^ m i * V j ^ (e i - m i)) = 1 := by
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,
        show (∑ i ∈ S, m i) = _ from hme, ← mul_pow]
    unfold U V; rw [← mul_pow,hpair,one_pow,one_pow]
  simp only [hc',Finset.sum_const,I,Finset.card_range,nsmul_eq_mul,mul_one] at h
  exact hr ((CharP.cast_eq_zero_iff K p r).mp h)

variable [Finite F] [Finite E] [Algebra F E] [Fact p.Prime] [CharP F p]

private lemma full_action (b : Basis (Fin n) F E) (z : Eˣ) (hz : orderOf z = r)
    (hr : r.Prime) (hN : Algebra.norm F z.val = 1) (idx : Fin n → ℕ)
    (w : Fin n → E) (hw : ∀ i, w i = z.val ^ Nat.card F ^ idx i)
    (hi : Function.Injective w) :
    ∃ X : SL(n, F), orderOf X = r ∧ ∃ P Q : Matrix (Fin n) (Fin n) E, ∀ m : ℕ,
      P * (algebraMap F E).mapMatrix X.val ^ m * Q = diagonal w ^ m := by
  let _ := Fintype.ofFinite F
  let T := Algebra.lmul F E z.val
  have ht : LinearMap.det T = 1 := hN
  let x := toSL b T ht
  have horder : orderOf x = r := by
    let : Fact r.Prime := ⟨hr⟩
    apply orderOf_eq_prime
    · apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_pow]
      change (LinearMap.toMatrix b b (Algebra.lmul F E z.val)) ^ r = _
      rw [LinearMap.toMatrix_pow,← map_pow, ← Units.val_pow_eq_pow_val,← hz,
        pow_orderOf_eq_one,Units.val_one,map_one,LinearMap.toMatrix_one,
          Matrix.SpecialLinearGroup.coe_one]
    intro he
    have ht' : T = 1 := (LinearMap.toMatrix b b).injective ((congrArg Subtype.val he).trans
      (LinearMap.toMatrix_one b).symm)
    have hz' : z = 1 := Units.ext (Algebra.lmul_injective (R := F) (ht'.trans
      (map_one (Algebra.lmul F E)).symm))
    rw [hz',orderOf_one] at hz; exact hr.ne_one hz.symm
  let fr := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  let L (i : Fin n) := (fr ^ idx i).toLinearMap
  refine ⟨x,horder,diagonalize b T 1 L w hi (by intro i; simp [L]) ?_⟩
  intro i u
  change (fr ^ idx i) (z.val * u) = w i * (fr ^ idx i) u
  rw [map_mul,hw,AlgEquiv.coe_pow]
  simp only [fr,FiniteField.coe_frobeniusAlgEquivOfAlgebraic,pow_iterate,Nat.card_eq_fintype_card]

omit [Finite E] [CharP F p] in
/-- For a silent weight with exponents below the field size `p ^ k` and an element satisfying
`Missing p`, transport the norm sum through the given diagonalisation of all powers to an infinite
extension of characteristic `p`. -/
lemma diagonal_extension (hq : Nat.card F = p ^ k) {e : Fin n → ℕ} (he : ∀ i, e i < Nat.card F)
    (hs : Silent p F e) (x : SL(n, F)) (hm : Missing p (QuotientGroup.mk'
      (Subgroup.center SL(n, F)) x))
    (w : Fin n → E) (P Q : Matrix (Fin n) (Fin n) E)
    (hd : ∀ m : ℕ, P * (algebraMap F E).mapMatrix x.val ^ m * Q = diagonal w ^ m)
    [Infinite K] [CharP K p] (ι : E →+* K) (A B : Matrix (Fin n) (Fin n) K) :
    ∑ m ∈ Finset.range (orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) x)),
      weight e (A * diagonal (ι ∘ w) ^ m * B) = 0 := by
  let φ := ι.comp (algebraMap F E)
  have h := Jet.extend_silent hq φ he hs x hm (A*ι.mapMatrix P) (ι.mapMatrix Q * B)
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro j _
  have hh : diagonal (ι ∘ w) = ι.mapMatrix (diagonal w) := by
    ext i j; change _ = ι (diagonal w i j); simp [diagonal_apply,apply_ite ι]
  rw [hh, ← map_pow, ← hd]
  simp only [_root_.map_mul,_root_.map_pow,mul_assoc]; rfl

/-- In even dimension `n ≥ 4` over a field of size `p ^ k` with `p` an odd prime and `k > 0`, a
degree-`n` extension forces the odd-cut exponents of a silent weight below the field size to have
even sum and no split. -/
theorem obstruction (hq : Nat.card F = p ^ k) (hk : 0 < k) (hp : p ≠ 2)
    (hn : n = 2 * b) (hb : 2 ≤ b) (hE : finrank F E = 2 * b)
    (e : Fin n → ℕ) (he : ∀ i, e i < Nat.card F) (hs : Silent p F e) :
    Even (∑ i ∈ oddCuts n, e i) ∧ ¬ CanSplit p (oddCuts n) e := by
  classical
  have hq' : 2 < Nat.card F := by
    rw [hq]
    have := (Fact.out : p.Prime).two_le
    exact lt_of_lt_of_le (by omega : 2 < p) (Nat.le_self_pow hk.ne' p)
  obtain ⟨r,hr,hrd,hprim⟩ := primitive hq' (by omega : 3 ≤ 2*b)
  have hqp : p ∣ Nat.card F := hq.symm ▸ dvd_pow_self p hk.ne'
  obtain ⟨hrq,hrp,hpq,hc⟩ := primitive_info (by omega : 1 < Nat.card F) (by omega : 1 < 2*b)
    hr (Fact.out : p.Prime) hqp hrd hprim
  have hplus := plus_dvd (by omega : 1 < Nat.card F) (by omega : 0 < b) hr hrd hprim
  have hodd : Odd r := hr.odd_of_ne_two (by
    intro h
    have hodd : Odd (Nat.card F) := Nat.coprime_two_right.mp (by rwa [h] at hc)
    exact hrq (by rw [h]; rw [Nat.dvd_iff_mod_eq_zero]; obtain ⟨x,hx⟩ := hodd; omega))
  rw [← Nat.card_units] at hrq hpq
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have hdiv : r ∣ orderOf a := by
    rw [ha,Nat.card_units,Module.natCard_eq_pow_finrank (K := F) (V := E),hE]; exact hrd
  let z := a ^ (orderOf a / r)
  have hz : orderOf z = r := orderOf_pow_orderOf_div (orderOf_pos a).ne' hdiv
  let β := Module.finBasisOfFinrankEq F E (n := n) (hE.trans hn.symm)
  let w (i : Fin n) := z.val ^ Nat.card F ^ position b i
  obtain ⟨hi,hpair⟩ := even_pairs z hz hc hplus hprim hn
  obtain ⟨X,hX,P,Q,hPQ⟩ := full_action β z hz hr (norm_one z hz hr hrq)
    (position b) w (fun _ => rfl) hi
  have hπ := project_prime X hX hr hrq
  have hmiss := full_degree_missing (j := 0) (p := p) (by omega : 0 < n) (by omega : n < 2*b+2*b)
    (by omega) hr hrp hrq hpq (a := 0) (by simpa using hprim) (QuotientGroup.mk'
      (Subgroup.center SL(n, F)) X)
    (by simpa using hπ)
  have hpar := force_parity hp (by rw [hn]; exact even_two_mul _) hs X
    (orderOf_dvd_iff_pow_eq_one.mp hX.dvd) hodd hπ hmiss
  refine ⟨hpar,?_⟩
  intro hsplit
  let v : Fin n := ⟨n-1,by omega⟩
  have hv : v.val = n-1 := rfl
  let e' := Function.update e v 0
  have he' (i) : e' i < Nat.card F := by
    by_cases h : i = v
    · subst i; simp only [e',Function.update_self]; omega
    rw [show e' i = e i from Function.update_of_ne h _ _]; exact he i
  have hs' := erase_last hs v (by intro i; omega)
  have hv' (i : Fin n) (hi : i.val+1=n) : e' i = 0 := by
    have h : i = v := by omega
    subst i; exact Function.update_self _ _ _
  have hsplit' : CanSplit p (oddCuts n) e' := by
    obtain ⟨m,hm,hms⟩ := hsplit
    have hev (i) (hi : i ∈ oddCuts n) : e' i = e i := by
      have := (Finset.mem_filter.mp hi).2
      exact Function.update_of_ne (show i ≠ v by omega) _ _
    refine ⟨m,fun i hi => by rw [hev i hi]; exact hm _ hi,hms.trans ?_⟩
    exact Finset.sum_congr rfl fun i hi => by rw [hev i hi]
  let K := AlgebraicClosure E
  let ι := algebraMap E K
  let : CharP E p := charP_of_injective_algebraMap' F p
  let : CharP K p := charP_of_injective_algebraMap' E p
  have hpw : Pairs.Paired (ι ∘ w) := by
    intro i j hii hij
    rw [Function.comp_apply,Function.comp_apply,← map_mul,hpair i j hii hij,map_one]
  have hpr : ¬p ∣ r := fun h => hrp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hr).mp h).symm
  apply split_detect hn hb hpr _ hpw e' hv' hsplit'
  intro A B
  have h := diagonal_extension hq he' hs' X hmiss w P Q hPQ ι A B
  rwa [hπ] at h

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Spectral

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Join

/-!
# A digit bound for silent weights

Let `q = p ^ k` with `p` prime, `p ≥ 5` and `k ≥ 2`. In even dimension at least four, a silent
weight with exponents below `q` and final exponent zero is light (`light`).
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Border

open Matrix Row Flags Spectral

variable {F E : Type} [Field F] [Field E] {p n b r k : ℕ}

private lemma pad_order [Fact p.Prime] [CharP F p] (hr : r.Prime) (hrp : r ≠ p)
    (X : SL(n, F)) (hx : X ^ (p * r) = 1) (ho : orderOf (QuotientGroup.mk'
      (Subgroup.center SL(n, F)) X) = p * r) :
    ∃ Y : SL((n + 2), F), Y.val = pad (X.val ^ p) 1 ∧
      orderOf (QuotientGroup.mk' (Subgroup.center SL((n + 2), F)) Y) = p * r := by
  let Y : SL((n+2), F) := ⟨pad (X.val ^ p) 1,by rw [pad_det,det_pow,X.2,one_pow]⟩
  let π := QuotientGroup.mk' (Subgroup.center SL((n+2), F))
  have hpow (m : ℕ) : (Y^m).val = pad (X.val ^ (p*m)) (m:F) := by
    rw [Matrix.SpecialLinearGroup.coe_pow]
    change pad (X.val ^ p) (1:F) ^ m = _
    rw [pad_pow,mul_one,pow_mul]
  have hp : p.Prime := Fact.out
  refine ⟨Y,rfl, Nat.dvd_antisymm ?_ ?_⟩
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    have h : Y^(p*r) = 1 := by
      apply Subtype.ext
      rw [hpow, mul_comm p (p*r),pow_mul,← Matrix.SpecialLinearGroup.coe_pow,hx,
        Matrix.SpecialLinearGroup.coe_one,one_pow,Nat.cast_mul,CharP.cast_eq_zero F p,
        zero_mul,pad_one,Matrix.SpecialLinearGroup.coe_one]
    rw [← map_pow,h,map_one]
  let m := orderOf (π Y)
  have hZ : Y^m ∈ Subgroup.center SL((n+2), F) := (QuotientGroup.eq_one_iff _).mp (by
    change π (Y^m) = 1; rw [map_pow]; exact pow_orderOf_eq_one _)
  obtain ⟨c,_,hc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hZ
  rw [hpow] at hc
  have hc' := congrArg (fun A : Mat (n+2) F => A 0 0) hc
  change scalar _ c 0 0 = pad _ _ 0 0 at hc'
  rw [pad_00,scalar_apply,diagonal_apply_eq] at hc'
  subst c
  rw [map_one] at hc
  have hm : (m:F) = 0 := by
    rw [← pad_corner (X.val ^ (p*m)) (m:F),← hc,Matrix.one_apply,ite_eq_right (by simp)]
  have hv : X^(p*m) = 1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow,Matrix.SpecialLinearGroup.coe_one]
    ext i j
    rw [← pad_restrict (X.val ^ (p*m)) (m:F),← hc,Matrix.one_apply,Matrix.one_apply]
    simp [inner]
  have hπ : orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) X) ∣ p*m :=
    orderOf_dvd_of_pow_eq_one (by rw [← map_pow,hv,map_one])
  rw [ho] at hπ
  have hpr := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ r from fun h =>
    hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm)
  exact hpr.mul_dvd_of_dvd_of_dvd ((CharP.cast_eq_zero_iff F p m).mp hm)
    (Nat.dvd_of_mul_dvd_mul_left hp.pos hπ)

variable [Finite F] [Finite E] [Algebra F E] [Fact p.Prime] [CharP F p]

private lemma joined_light (hF : Nat.card F = p ^ k) (hk : 0 < k) (hp : 5 ≤ p)
    (hn : n = 2 * b + 2) (hb : 0 < b) (hE : Module.finrank F E = 2 * b)
    (hr : r.Prime) (hrd : r ∣ Nat.card F ^ (2 * b) - 1)
    (hprim : ∀ i, 0 < i → i < 2 * b → ¬ r ∣ Nat.card F ^ i - 1)
    {e : Fin (n + 2) → ℕ} (he : e (Fin.last (n + 1)) = 0)
    (hbnd : ∀ i, e i < Nat.card F) (hs : Silent p F e) : Light p (joined e) := by
  classical
  let K := AlgebraicClosure E
  let ι := algebraMap E K
  let φ := ι.comp (algebraMap F E)
  let : CharP E p := charP_of_injective_algebraMap' F p
  let : CharP K p := charP_of_injective_algebraMap' E p
  have hp' := (Fact.out : p.Prime)
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hqp : p ∣ Nat.card F := hF.symm ▸ dvd_pow_self p hk.ne'
  obtain ⟨hrq,hrp,hpq,_⟩ := primitive_info hq (by omega : 1 < 2*b) hr hp' hqp hrd hprim
  rw [← Nat.card_units] at hrq hpq
  obtain ⟨u,v,X,w,P,Q,hu,hv,hpair,hw₁,hw₂,hπ,hX,_,hPQ⟩ :=
    mixed_data hF hk (by omega) hn hb hE hr hrd hprim
  obtain ⟨Y,hY,ho⟩ := pad_order hr hrp X hX hπ
  have hm := wide_degree_missing (j := 1) (p := p) (by omega : 0 < n+2)
    (Or.inr (by rw [pow_one];omega : n+2 < 2*b + p^1))
      (by rw [pow_one];omega) hr hrp hrq hpq (a := 0)
    (by simpa using hprim) (QuotientGroup.mk' (Subgroup.center SL((n+2), F)) Y) (by simpa using ho)
  let d (i) := ι (w i ^ p)
  have hpair' : Pairs.Paired d := by
    intro i j hi hj; unfold d; rw [← map_mul,← mul_pow,hpair i j hi hj,one_pow,map_one]
  have hv' : (∏ i, d i) = 1 := by
    have h0 := hPQ 0
    simp only [pow_zero,mul_one,Nat.cast_zero,transvection_zero] at h0
    have h0' : P.det * Q.det = 1 := by rw [← det_mul,h0,det_one]
    have h1 := hPQ p
    rw [CharP.cast_eq_zero E p,transvection_zero,one_mul,diagonal_pow] at h1
    have h1' := congrArg Matrix.det h1
    rw [det_mul,det_mul,det_pow, ← RingHom.map_det,X.2,map_one,one_pow,
      mul_one,h0',det_diagonal] at h1'
    unfold d; rw [← map_prod]; exact (congrArg ι h1'.symm).trans (map_one ι)
  have hN : Null (fun j => pad (diagonal d ^ j) (j:K)) (p*r) (weight e) := by
    intro A B
    have h := Jet.extend_silent hF φ hbnd hs Y hm (A*pad (ι.mapMatrix P) 0)
      (pad (ι.mapMatrix Q) 0*B)
    rw [ho,hY,pad_map,map_one,map_pow] at h
    refine (Finset.sum_congr rfl ?_).trans h
    intro j _
    have hQ := hPQ (p*j)
    rw [Nat.cast_mul,CharP.cast_eq_zero E p,zero_mul,transvection_zero,one_mul,pow_mul,
      pow_mul (diagonal w),diagonal_pow w p] at hQ
    have hd' : diagonal d = ι.mapMatrix (diagonal (w ^ p)) := by
      ext i k; change _ = ι (diagonal (w^p) i k); simp [d,diagonal_apply,apply_ite ι]
    have hstep : diagonal d ^ j = ι.mapMatrix P * (φ.mapMatrix X.val ^ p)^j * ι.mapMatrix Q := by
      rw [hd',← map_pow,← hQ]; simp only [_root_.map_mul,_root_.map_pow]; rfl
    dsimp only
    rw [hstep, pad_pow, mul_one]
    have hmul : pad (ι.mapMatrix P) 0 * pad ((φ.mapMatrix X.val ^ p)^j) (j:K) *
        pad (ι.mapMatrix Q) 0 = pad (ι.mapMatrix P * (φ.mapMatrix X.val ^ p)^j *
          ι.mapMatrix Q) (j:K) := by
      rw [pad_multiply, pad_multiply, zero_add, add_zero]
    rw [← hmul]; simp only [mul_assoc]
  have hpr : ¬p ∣ r := fun h => hrp ((Nat.prime_dvd_prime_iff_eq hp' hr).mp h).symm
  intro m
  exact (test_degree (K := K) Finset.univ (joined e) hpr
    (outer_equation u v (by omega) (by omega) (by intro i;omega) d hpair'
      (by simp [d,hw₁]) (by simp [d,hw₂]) (by rwa [det_diagonal]) e he hN) m).trans_le
        (Nat.sub_le _ _)

private lemma odd_light (hF : Nat.card F = p ^ k) (hk : 0 < k) (hp : 5 ≤ p)
    (hn : n = 2 * b + 2) (hb : 0 < b) (hE : Module.finrank F E = 2 * b)
    (hr : r.Prime) (hrd : r ∣ Nat.card F ^ (2 * b) - 1)
    (hprim : ∀ i, 0 < i → i < 2 * b → ¬ r ∣ Nat.card F ^ i - 1)
    {e : Fin n → ℕ} (he : ∀ i : Fin n, i.val + 1 = n → e i = 0)
    (hbnd : ∀ i, e i < Nat.card F) (hs : Silent p F e) (m : ℕ) :
    ∑ i ∈ oddCuts n, e i / p ^ m % p < p := by
  classical
  let K := AlgebraicClosure E
  let ι := algebraMap E K
  let : CharP E p := charP_of_injective_algebraMap' F p
  let : CharP K p := charP_of_injective_algebraMap' E p
  have hp' := (Fact.out : p.Prime)
  have hqp : p ∣ Nat.card F := hF.symm ▸ dvd_pow_self p hk.ne'
  have hrp := (primitive_info Finite.one_lt_card (by omega : 1 < 2*b) hr hp' hqp hrd hprim).2.1
  obtain ⟨u,v,X,w,P,Q,hu,hv,hpair,hw₁,hw₂,hπ,hX,hmiss,hPQ⟩ :=
    mixed_data hF hk (by omega) hn hb hE hr hrd hprim
  have hd : Pairs.Paired (ι ∘ w) := by
    intro i j hii hij; rw [Function.comp_apply,Function.comp_apply,
      ← map_mul,hpair _ _ hii hij,map_one]
  have hpr : ¬p ∣ r := fun h => hrp ((Nat.prime_dvd_prime_iff_eq hp' hr).mp h).symm
  apply lt_of_lt_of_le _ (Nat.sub_le p 1)
  apply test_degree (K := K) _ _ hpr _ m
  intro a ha
  let t (i : ℕ) := (i:K)
  have hl := linear_forms u v (by omega) (by omega) (by intro i;omega) _ hd
    (by simp [hw₁]) (by simp [hw₂]) e (he v (by omega)) (p*r) (fun _ => 1) t
    (by simpa only [one_mul] using mixed_relation hF u v X w P Q hπ hmiss hPQ e hbnd hs ι)
    (fun _ => 1) a (fun i hi j hj => by simpa [t,add_comm] using ha i hi j hj)
  simpa only [one_mul,t,add_comm (a _)] using hl

omit [Finite F] [Finite E] [Algebra F E] [CharP F p] [Fact p.Prime] in
/-- For `p > 2` and `k ≥ 2`, the base `p ^ k` has a primitive prime divisor in every degree above
one. -/
lemma primitive_power {d : ℕ} (hp : 2 < p) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (p ^ k) ^ d - 1 ∧ ∀ i, 0 < i → i < d → ¬ r ∣ (p ^ k) ^ i - 1 := by
  obtain ⟨r,hr,hdiv,hm⟩ := primitive hp (by nlinarith : 3 ≤ k*d)
  refine ⟨r,hr,by rwa [← pow_mul],?_⟩
  intro i hi hil
  rw [← pow_mul]
  exact hm _ (Nat.mul_pos (by omega) hi) (Nat.mul_lt_mul_of_pos_left hil (by omega))

omit [Finite F] [Finite E] [Algebra F E] [CharP F p] in
private lemma larger (hp : 5 ≤ p) (hk : 2 ≤ k) (hb : 0 < b) {e : Fin (2 * b + 2 + 2) → ℕ}
    (he : e (Fin.last (2 * b + 2 + 1)) = 0) (hw : ∀ i, e i < p ^ k)
    (hs : Silent p (GaloisField p k) e) : Light p e := by
  let F := GaloisField p k
  have hq : Nat.card F = p^k := GaloisField.card p k (by omega)
  obtain ⟨E,_,_,_,hE⟩ := field_extension p k (2*b) (by omega)
  obtain ⟨D,_,_,_,hD⟩ := field_extension p k (2*(b+1)) (by omega)
  obtain ⟨r,hr,hrd,hprim⟩ := primitive_power (by omega : 2 < p) hk (by omega : 2 ≤ 2*b)
  obtain ⟨s,hs',hsd,hpri⟩ := primitive_power (by omega : 2 < p) hk (by omega : 2 ≤ 2*(b+1))
  rw [← hq] at hrd hprim hsd hpri hw
  apply unjoin e he (by omega : 0 < p)
  · refine odd_light hq (by omega) hp (by omega) (by omega) hD hs' hsd hpri ?_ hw hs
    intro i hi
    rw [show i = Fin.last (2*b+2+1) by apply Fin.ext; rw [Fin.val_last]; omega,he]
  exact joined_light hq (by omega) hp rfl hb hE hr hrd hprim he hw hs

omit [Finite F] [Finite E] [Algebra F E] [CharP F p] in
/-- For prime `p ≥ 5`, `k ≥ 2` and even `n ≥ 4`, a silent weight over `𝔽_(p^k)` with exponents below
the field size and last exponent zero has light digits. -/
theorem light (hp : 5 ≤ p) (hk : 2 ≤ k) (hn : 4 ≤ n) (hen : Even n) {e : Fin n → ℕ}
    (he : ∀ i : Fin n, i.val + 1 = n → e i = 0) (hw : ∀ i, e i < p ^ k)
    (hs : Silent p (GaloisField p k) e) : Light p e := by
  by_cases h : n ≤ p
  · let l : Fin n := ⟨n-1,by omega⟩
    have hl : l.val = n-1 := rfl
    have hq := GaloisField.card p k (by omega)
    exact light_of_small (by omega) h hq (by rwa [hq]) hs l (by intro i; omega) (he l (by omega))
  obtain ⟨a,ha⟩ := hen
  let b := a-2
  have hb : 0 < b := by unfold b; omega
  have hnb : n = 2*b+2+2 := by unfold b; omega
  clear ha
  subst n
  exact larger hp hk hb (he _ rfl) hw hs

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Border

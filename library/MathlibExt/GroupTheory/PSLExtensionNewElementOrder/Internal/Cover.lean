/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.TwoBlocks
public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Light

/-!
# Even dimension at least six

Let `n` be even and at least six, and let `q = p ^ k` with `p` prime, `p ≥ 5` and `k ≥ 2`. Choose
consecutive block sizes adding up to `n - 1`, and keep a fixed line. Reciprocal pairs in the even
block and the determinant-one condition on the other block give subproducts equal to one in every
size. Thus no light weight with exponents below `q` is silent (`no_light`).
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.TwoBlocks

open Matrix Module Row Flags Spectral

variable {F E D K : Type} [Field F] [Field E] [Field D] [Field K]
    {n b w d p q r s k : ℕ}

private lemma cover (a : Fin n → K) (hl : 2 * b < n) (hn : n ≤ 2 * b + 2 * b + 2)
    (hp : ∀ i j : Fin n, i.val % 2 = 0 → j.val = i.val + 1 → j.val < 2 * b → a i * a j = 1)
    (l : Fin n) (hv : l.val + 1 = n) (ha : a l = 1) (ht : ∏ i, a i = 1) : Covers a := by
  have he (m : ℕ) (hm : m ≤ b) : ∃ S : Finset (Fin n), S.card = 2*m ∧ (∏ i ∈ S, a i) = 1 ∧
      ∀ i ∈ S, i.val < 2*m := by
    induction m with
    | zero => exact ⟨∅, by simp⟩
    | succ m ih =>
      obtain ⟨S,hs,h₁,h₂⟩ := ih (by omega)
      let i : Fin n := ⟨2*m,by omega⟩
      let j : Fin n := ⟨2*m+1,by omega⟩
      have hi : i.val = 2*m := rfl
      have hj : j.val = 2*m+1 := rfl
      have hj' : j ∉ S := fun h => by have := h₂ _ h; omega
      have hi' : i ∉ insert j S := by
        intro h; rcases Finset.mem_insert.mp h with h|h
        · omega
        have := h₂ _ h; omega
      refine ⟨insert i (insert j S), ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi',Finset.card_insert_of_notMem hj',hs]; omega
      · rw [Finset.prod_insert hi',Finset.prod_insert hj',h₁,mul_one]
        exact hp i j (by omega) (by omega) (by omega)
      intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl|rfl|h
      · omega
      · omega
      have := h₂ _ h; omega
  have hsmall (j : ℕ) (hj : j ≤ 2*b+1) : ∃ S : Finset (Fin n), S.card = j ∧ ∏ i ∈ S, a i = 1 := by
    obtain ⟨S,hc,hp,hi⟩ := he (j/2) (by omega)
    by_cases ht : j = 2*(j/2)
    · exact ⟨S,by omega,hp⟩
    have hh : l ∉ S := fun h => by have := hi _ h; omega
    exact ⟨insert l S,by rw [Finset.card_insert_of_notMem hh]; omega,
      by rw [Finset.prod_insert hh,ha,hp,one_mul]⟩
  intro j hj
  by_cases h : j ≤ 2*b+1
  · exact hsmall j h
  obtain ⟨S,hS,hS'⟩ := hsmall (n-j) (by omega)
  refine ⟨Sᶜ,by rw [Finset.card_compl,Fintype.card_fin,hS]; omega,?_⟩
  simpa only [hS',one_mul,ht] using Finset.prod_mul_prod_compl S a

private lemma conj_order [Algebra F E] [Algebra F K] (σ : E →ₐ[F] K) (z : Eˣ) (hz : orderOf z = r)
    (hc : q.Coprime r) (i : ℕ) : orderOf (σ (z.val ^ q ^ i)) = r := by
  have he : orderOf (z ^ q^i) = r := (Nat.Coprime.orderOf_pow
    (by rw [hz]; exact hc.symm.pow_right _)).trans hz
  rw [← Units.val_pow_eq_pow_val, ← he]
  exact orderOf_injective (σ.toMonoidHom.comp (Units.coeHom E))
    (σ.injective.comp Units.val_injective) (z ^ q^i)

private lemma choose_z [Finite E] [Algebra F E] (hd : finrank F E = d)
    (h : Degree (Nat.card F) d r) : ∃ z : Eˣ, orderOf z = r ∧ Algebra.norm F z.val = 1 := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have hdiv : r ∣ orderOf a := by
    rw [ha,Nat.card_units,Module.natCard_eq_pow_finrank (K := F) (V := E),hd]; exact h.divides
  let z := a ^ (orderOf a / r)
  have hz : orderOf z = r := orderOf_pow_orderOf_div (orderOf_pos a).ne' hdiv
  exact ⟨z,hz,norm_one z hz h.prime
    (by rw [Nat.card_units]; exact h.prime.coprime_iff_not_dvd.mp h.coprime)⟩

private lemma action [Finite F] [Finite E] [Finite D] [Algebra F E] [Algebra F D]
    (β : Basis (Fin n) F (E × D × F)) (z : Eˣ) (y : Dˣ) (hz : orderOf z = r) (hy : orderOf y = s)
    (hR : Algebra.norm F z.val = 1) (hS : Algebra.norm F y.val = 1) (hrs : r.Coprime s) :
    let T := (Algebra.lmul F E z.val).prodMap ((Algebra.lmul F D y.val).prodMap (1 : End F F))
    ∃ X : SL(n, F), X.val = LinearMap.toMatrix β β T ∧
      orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) X) = r*s := by
  intro T
  have hdet : LinearMap.det T = 1 := by
    unfold T; rw [LinearMap.det_prodMap, LinearMap.det_prodMap,← Algebra.norm_apply,
      ← Algebra.norm_apply,hR,hS,map_one,one_mul,one_mul]
  let X := toSL β T hdet
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  have ht (m : ℕ) (u : E × D × F) : (T^m) u = (z.val^m * u.1,y.val^m * u.2.1,u.2.2) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp,ih]
      change (z.val * (z.val^m*u.1),y.val * (y.val^m*u.2.1),u.2.2) = _
      rw [pow_succ',pow_succ' y.val,mul_assoc,mul_assoc]
  have hX (m : ℕ) : (X^m).val = LinearMap.toMatrix β β (T^m) := by
    rw [Matrix.SpecialLinearGroup.coe_pow]; exact LinearMap.toMatrix_pow _ _ _
  refine ⟨X,rfl,Nat.dvd_antisymm ?_ ?_⟩
  · have he : T^(r*s) = 1 := by
      apply LinearMap.ext; intro u
      rw [ht,← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,
        orderOf_dvd_iff_pow_eq_one.mp (show orderOf z ∣ r*s by rw [hz]; exact dvd_mul_right _ _),
        orderOf_dvd_iff_pow_eq_one.mp (show orderOf y ∣ r*s by rw [hy]; exact dvd_mul_left _ _),
        Units.val_one,Units.val_one,one_mul,one_mul]; rfl
    rw [orderOf_dvd_iff_pow_eq_one,← map_pow, show X^(r*s) = 1 from Subtype.ext (by
      rw [hX,he,LinearMap.toMatrix_one,Matrix.SpecialLinearGroup.coe_one]),map_one]
  let m := orderOf (π X)
  have hZ : X^m ∈ Subgroup.center SL(n, F) := (QuotientGroup.eq_one_iff _).mp (by
    change π (X^m) = 1; rw [map_pow]; exact pow_orderOf_eq_one _)
  obtain ⟨c,_,hc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hZ
  have he : T^m = c • (1 : End F (E × D × F)) := by
    apply (LinearMap.toMatrix β β).injective
    rw [← hX,map_smul,LinearMap.toMatrix_one,Matrix.smul_one_eq_diagonal]
    exact hc.symm
  have h₁ := DFunLike.congr_fun he (1,1,1)
  rw [ht,LinearMap.smul_apply,one_apply_eq_self] at h₁
  have hc' : c = 1 := by simpa using (congrArg (fun u : E × D × F => u.2.2) h₁).symm
  rw [hc',one_smul,mul_one,mul_one] at h₁
  have hzr : z^m = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact congrArg Prod.fst h₁)
  have hys : y ^ m = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact congrArg (fun t => t.2.1) h₁
  exact hrs.mul_dvd_of_dvd_of_dvd (hz ▸ orderOf_dvd_of_pow_eq_one hzr)
    (hy ▸ orderOf_dvd_of_pow_eq_one hys)

private lemma spectrum [Finite F] [Finite E] [Finite D] [Algebra F E] [Algebra F D] [Algebra F K]
    (β : Basis (Fin n) F (E × D × F)) (z : Eˣ) (y : Dˣ)
    (σ : E →ₐ[F] K) (τ : D →ₐ[F] K) (w b : ℕ)
    (a : Fin n → K) (ha : ∀ i, a i = if i.val < 2 * b then σ (z.val ^ Nat.card F ^ position b i)
      else if i.val < 2 * b + w then τ (y.val ^ Nat.card F ^ (i.val - 2 * b)) else 1)
    (hi : Function.Injective a) :
    let T := (Algebra.lmul F E z.val).prodMap ((Algebra.lmul F D y.val).prodMap (1 : End F F))
    ∃ A B : Mat n K, ∀ m : ℕ, A * (algebraMap F K).mapMatrix (LinearMap.toMatrix β β T) ^ m * B =
      diagonal a ^ m := by
  classical
  intro T
  let _ := Fintype.ofFinite F
  let fr := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  let fr' := FiniteField.frobeniusAlgEquivOfAlgebraic F D
  let G := LinearMap.snd F E (D × F)
  let L (i : Fin n) : E × D × F →ₗ[F] K :=
    if i.val < 2*b then σ.toLinearMap.comp ((fr ^ position b i).toLinearMap.comp
      (LinearMap.fst F E _))
    else if i.val < 2*b+w then τ.toLinearMap.comp ((fr' ^ (i.val-2*b)).toLinearMap.comp
      ((LinearMap.fst F D F).comp G))
    else (Algebra.linearMap F K).comp ((LinearMap.snd F D F).comp G)
  apply diagonalize β T (1,1,1) L a hi
  · intro i; unfold L; split_ifs <;> simp [G]
  intro i u
  have hφ (l) : (fr ^ l) z.val = z.val ^ Nat.card F ^ l := by
    rw [AlgEquiv.coe_pow]
    simp only [fr, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,pow_iterate,
      Nat.card_eq_fintype_card]
  have hψ (l) : (fr' ^ l) y.val = y.val ^ Nat.card F ^ l := by
    rw [AlgEquiv.coe_pow]
    simp only [fr', FiniteField.coe_frobeniusAlgEquivOfAlgebraic,pow_iterate,
      Nat.card_eq_fintype_card]
  rw [ha]; unfold L; split_ifs
  · change σ ((fr ^ position b i) (z.val*u.1)) = _ * σ ((fr ^ position b i) u.1)
    rw [map_mul,hφ,map_mul]
  · change τ ((fr' ^ (i.val-2*b)) (y.val*u.2.1)) = _ * τ ((fr' ^ (i.val-2*b)) u.2.1)
    rw [map_mul,hψ,map_mul]
  rw [one_mul]; rfl

private lemma fit_spectrum [Finite F] [Algebra F E] [Algebra F D] [Algebra F K]
    (z : Eˣ) (y : Dˣ) (hz : orderOf z = r) (hy : orderOf y = s)
    (h : Degree (Nat.card F) (2 * b) r) (g : Degree (Nat.card F) w s) (hrs : r ≠ s)
    (hc : (Nat.card F).Coprime r) (hc' : (Nat.card F).Coprime s)
    (σ : E →ₐ[F] K) (τ : D →ₐ[F] K) (hn : n = 2 * b + w + 1)
    (a : Fin n → K) (ha : ∀ i, a i = if i.val < 2 * b then σ (z.val ^ Nat.card F ^ position b i)
      else if i.val < 2 * b + w then τ (y.val ^ Nat.card F ^ (i.val - 2 * b)) else 1) :
    Function.Injective a ∧ (∀ i j : Fin n, i.val % 2 = 0 → j.val = i.val + 1 →
      j.val < 2 * b → a i * a j = 1) := by
  let Z (l : ℕ) := σ (z.val ^ Nat.card F ^ l)
  let Y (l : ℕ) := τ (y.val ^ Nat.card F ^ l)
  have hZ (l) : orderOf (Z l) = r := conj_order σ z hz hc l
  have hY (l) : orderOf (Y l) = s := conj_order τ y hy hc' l
  have hZ₁ (l) : Z l ≠ 1 := fun h' => h.prime.ne_one (by rw [← hZ l,h',orderOf_one])
  have hY₁ (l) : Y l ≠ 1 := fun h' => g.prime.ne_one (by rw [← hY l,h',orderOf_one])
  have hZY (i j) : Z i ≠ Y j := fun h => hrs (by rw [← hZ i,h,hY])
  constructor
  · intro i j hij
    rw [ha, ha] at hij
    split_ifs at hij with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    · exact pos_inj i j h₁ h₂ (powers_injective z hz hc h.first (pos_lt i h₁) (pos_lt j h₂)
        (σ.injective hij))
    · exact (hZY _ _ hij).elim
    · exact (hZ₁ _ hij).elim
    · exact (hZY _ _ hij.symm).elim
    · have hv : i.val-2*b = j.val-2*b := powers_injective y hy hc' g.first
        (show i.val-2*b < w by omega) (show j.val-2*b < w by omega) (τ.injective hij)
      omega
    · exact (hY₁ _ hij).elim
    · exact (hZ₁ _ hij.symm).elim
    · exact (hY₁ _ hij.symm).elim
    omega
  intro i j hi hj hlt
  have hb : 0 < b := by have := h.large; omega
  have hp := plus_dvd Finite.one_lt_card hb h.prime h.divides h.first
  have hz' : z ^ (Nat.card F ^ b+1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hz]; exact hp)
  have hz₁ : z.val ^ (Nat.card F ^ b+1) = 1 := by rw [← Units.val_pow_eq_pow_val,hz',Units.val_one]
  rw [ha,ha,ite_eq_left (show i.val < 2*b by omega),ite_eq_left hlt,← map_mul,
    pos_pair i j hi hj,← pow_add,pow_add (Nat.card F)]
  rw [show Nat.card F ^ position b i + Nat.card F ^ position b i * Nat.card F^b =
        (Nat.card F^b + 1) * Nat.card F ^ position b i by ring,pow_mul,hz₁,one_pow,map_one]

private lemma detect [Finite F] [Finite E] [Finite D] [Algebra F E] [Algebra F D]
    [Fact p.Prime] [CharP F p] (hq : Nat.card F = p ^ k) (hk : 0 < k)
    (h : Degree (Nat.card F) (2 * b) r) (g : Degree (Nat.card F) w s) (cop : (2 * b).Coprime w)
    (hne : 2 * b ≠ w) (hw : w ≤ 2 * b + 1) (hn : n = 2 * b + w + 1) (hE :
      finrank F E = 2 * b) (hD : finrank F D = w)
    (e : Fin n → ℕ) (he : ∀ i, e i < Nat.card F) (hl : Light p e) (hs : Silent p F e) : False := by
  classical
  let K := AlgebraicClosure F
  let σ : E →ₐ[F] K := IsAlgClosed.lift
  let τ : D →ₐ[F] K := IsAlgClosed.lift
  let : CharP K p := charP_of_injective_algebraMap' F p
  have hp := (Fact.out : p.Prime)
  have hd₀ := h.large
  have hw₀ := g.large
  have hrs := h.neq g hne
  have hdv : p ∣ Nat.card F := hq.symm ▸ dvd_pow_self p hk.ne'
  obtain ⟨_,hrp,_,hc⟩ := primitive_info Finite.one_lt_card h.large h.prime hp hdv h.divides h.first
  obtain ⟨_,hsp,_,hc'⟩ := primitive_info Finite.one_lt_card g.large g.prime hp hdv g.divides g.first
  obtain ⟨z,hz,hR⟩ := choose_z hE h
  obtain ⟨y,hy,hS⟩ := choose_z hD g
  let β := Module.finBasisOfFinrankEq F (E × D × F) (n := n)
    (by rw [finrank_prod,finrank_prod,hE,hD,finrank_self,hn,add_assoc])
  obtain ⟨X,hX,hπ⟩ := action β z y hz hy hR hS ((Nat.coprime_primes h.prime g.prime).mpr hrs)
  have hm := missing h g cop hrp hsp hn (QuotientGroup.mk' (Subgroup.center SL(n, F)) X) hπ
  let a (i : Fin n) := if i.val < 2*b then σ (z.val ^ Nat.card F ^ position b i)
      else if i.val < 2*b+w then τ (y.val ^ Nat.card F ^ (i.val-2*b)) else 1
  obtain ⟨hi,hpair⟩ := fit_spectrum z y hz hy h g hrs hc hc' σ τ hn a (fun _ => rfl)
  obtain ⟨P,Q,hPQ⟩ := spectrum β z y σ τ w b a (fun _ => rfl) hi
  have hdiag (m) : P * (algebraMap F K).mapMatrix X.val ^ m * Q =
    diagonal a ^ m := by rw [hX]; exact hPQ m
  have hdet : ∏ i, a i = 1 := by
    have h0 := hdiag 0
    rw [pow_zero,mul_one,pow_zero] at h0
    have h₀ : P.det * Q.det = 1 := by rw [← det_mul,h0,det_one]
    have h1 := congrArg Matrix.det (hdiag 1)
    rw [pow_one,pow_one,det_mul,det_mul,← RingHom.map_det,X.2,map_one,mul_one,h₀,det_diagonal] at h1
    exact h1.symm
  have ha : ∀ i, a i ≠ 0 := fun i => (Finset.prod_ne_zero_iff.mp
    (hdet ▸ one_ne_zero : ∏ i,a i ≠ 0)) i
    (Finset.mem_univ _)
  have hpr : ¬ p ∣ r*s := hp.not_dvd_mul (fun h₁ => hrp
    ((Nat.prime_dvd_prime_iff_eq hp h.prime).mp h₁).symm)
    (fun h₁ => hsp ((Nat.prime_dvd_prime_iff_eq hp g.prime).mp h₁).symm)
  let l : Fin n := ⟨2*b+w,by omega⟩
  have hcov : Covers a := cover a (by omega : 2*b<n) (by omega) hpair l
    (by change 2*b+w+1=n;omega) (by simp [a,l]) hdet
  refine not_null a ha hpr (by simpa only [hq] using he : ∀ i, e i < p^k) hl
    (fit_of_cover (by omega) hdet hcov p k e) ?_
  intro A B
  have hv := Jet.extend_silent hq (algebraMap F K) he hs X hm (A*P) (Q*B)
  rw [hπ] at hv
  refine (Finset.sum_congr rfl ?_).trans hv
  intro j _; dsimp only; rw [← hdiag]; simp only [mul_assoc]

/-- For even `n ≥ 6`, prime `p ≥ 5` and `k ≥ 2`, no light weight with exponents below `p ^ k` is
silent over the field of that size. -/
theorem no_light [Fact p.Prime] (hp : 5 ≤ p) (hk : 2 ≤ k) (hn : 6 ≤ n) (he : Even n)
    {e : Fin n → ℕ} (hw : ∀ i, e i < p ^ k) (hl : Light p e) : ¬ Silent p (GaloisField p k) e := by
  intro hs
  obtain ⟨b,w,hd,hw',hcop,hne,hwn,hn'⟩ : ∃ b w : ℕ, 2 ≤ 2*b ∧ 2 ≤ w ∧ (2*b).Coprime w ∧
      2*b ≠ w ∧ w ≤ 2*b+1 ∧ n = 2*b+w+1 := by
    obtain ⟨a,ha⟩ := he
    rcases Nat.even_or_odd a with ⟨b,hb⟩ | ⟨b,hb⟩
    · refine ⟨b, a-1,by omega,by omega,?_,by omega,by omega,by omega⟩
      rw [show 2*b = (a-1)+1 by omega,Nat.coprime_self_add_left]; simp
    refine ⟨b, a,by omega,by omega,?_,by omega,by omega,by omega⟩
    rw [show a = 2*b+1 by omega,Nat.coprime_self_add_right]; simp
  let F := GaloisField p k
  have hq : Nat.card F = p^k := GaloisField.card p k (by omega)
  obtain ⟨E,_,_,_,hE⟩ := field_extension p k (2*b) (by omega)
  obtain ⟨D,_,_,_,hD⟩ := field_extension p k w (by omega)
  obtain ⟨r,hr,hdiv,hfirst⟩ := Border.primitive_power (by omega : 2 < p) hk hd
  obtain ⟨s,hs',hdiv',hfirst'⟩ := Border.primitive_power (by omega : 2 < p) hk hw'
  rw [← hq] at hw hdiv hfirst hdiv' hfirst'
  exact detect hq (by omega) (r := r) (s := s) ⟨hr,hd,hdiv,hfirst⟩ ⟨hs',hw',hdiv',hfirst'⟩
    hcop hne hwn hn' hE hD e hw hl hs

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.TwoBlocks

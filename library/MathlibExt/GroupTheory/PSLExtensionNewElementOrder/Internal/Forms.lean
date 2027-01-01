/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Tori

/-!
# Primitive prime powers and alternating forms

Over a finite field of size `q` and characteristic `p`, suppose `r ≠ p` is prime, `r ∤ q - 1` and
`r ^ (a + 1)` divides no `q ^ i - 1` for `0 < i < d`. Under the order and dimension hypotheses of
`wide_degree_missing`, a projective element of this prime-power order times a power of the
characteristic cannot gain a further factor of the characteristic.

Over a finite field of characteristic two, `long_isometry` gives an isometry of such prime-power
order for a nondegenerate alternating form in positive even dimension. In odd dimension the dot
product splits into an alternating form and a line (`dot_decomp`).
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder

section EvenField
open Polynomial Module

private lemma primitive_power_plus {q b : ℕ} (hq : 1 < q) (he : 2 ∣ q) (hb : 0 < b) :
    ∃ r a : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ q - 1 ∧ r ^ (a + 1) ∣ q ^ b + 1 ∧
      ∀ i, 0 < i → i < 2 * b → ¬ r ^ (a + 1) ∣ q ^ i - 1 := by
  let n := 2 * b
  let M := q ^ n - 1
  let B := (cyclotomic n ℤ).eval (q : ℤ)
  have hn : 1 < n := by unfold n; omega
  have hm : M ≠ 0 := (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : n ≠ 0) hq)).ne'
  have hB : 1 < B.natAbs := lt_of_le_of_lt (by omega : 1 ≤ q - 1)
    (sub_one_lt_natAbs_cyclotomic_eval hn hq.ne')
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hB.ne'
  have hbase (j : ℕ) (hj : j ∣ n) (hlt : j < n) : (q ^ j - 1) * r ∣ M := by
    have h := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.mpr ⟨hj, hlt⟩)
    have h' := map_dvd (evalRingHom (q : ℤ)) h
    change eval (q : ℤ) ((X ^ j - 1) * cyclotomic n ℤ) ∣ eval (q : ℤ) (X ^ n - 1) at h'
    rw [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_sub, eval_pow, eval_X, eval_one] at h'
    have heval (i : ℕ) : (q : ℤ) ^ i - 1 = ((q ^ i - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (show 1 ≤ q ^ i from pow_pos (by omega : 0 < q) i),
        Nat.cast_pow, Nat.cast_one]
    rw [heval j, heval n] at h'
    have hn' := Int.natAbs_dvd_natAbs.mpr h'
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hn'
    exact (Nat.mul_dvd_mul (dvd_refl _) hd).trans hn'
  have hrM : r ∣ M := (dvd_mul_left _ _).trans (hbase 1 (one_dvd _) hn)
  have hr₂ : r ≠ 2 := by
    intro h
    have he₂ := Nat.dvd_sub (dvd_pow he (by omega : n ≠ 0)) (h ▸ hrM)
    have : 0 < q ^ n := pow_pos (by omega) _
    unfold M at he₂
    rw [show q ^ n - (q ^ n - 1) = 1 by omega] at he₂
    exact (by decide : ¬ 2 ∣ 1) he₂
  let m := r ^ M.factorization r
  have hdM : m ∣ M := Nat.ordProj_dvd _ _
  have hprim (i : ℕ) (hi : 0 < i) (hni : i < n) : ¬ m ∣ q ^ i - 1 := by
    intro h
    have hh := Nat.dvd_gcd (show m ∣ q ^ n - 1 from hdM) h
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at hh
    apply Nat.pow_succ_factorization_not_dvd hm hr
    rw [pow_succ]
    exact (Nat.mul_dvd_mul hh (dvd_refl _)).trans (hbase _ (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_le_right _ hi).trans_lt hni))
  have hplus : M = (q ^ b - 1) * (q ^ b + 1) := by
    unfold M n
    rw [mul_comm 2, pow_mul, sq]
    have : 0 < q ^ b := pow_pos (by omega) _
    rw [Nat.sub_mul, Nat.mul_add, mul_one, one_mul]
    omega
  have hrminus : ¬ r ∣ q ^ b - 1 := by
    intro h
    have hnot : ¬ r ∣ q ^ b + 1 := by
      intro h'
      have h2 := Nat.dvd_sub h' h
      have : 0 < q ^ b := pow_pos (by omega) _
      rw [show q ^ b + 1 - (q ^ b - 1) = 2 by omega] at h2
      exact hr₂ ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h2)
    rw [hplus] at hdM
    exact hprim b hb (by unfold n; omega)
      (((hr.coprime_iff_not_dvd.mpr hnot).pow_left _).dvd_of_dvd_mul_right hdM)
  have hrq : ¬ r ∣ q - 1 := fun h => hrminus (h.trans (by
    simpa using Nat.sub_dvd_pow_sub_pow q 1 b))
  have hmplus : m ∣ q ^ b + 1 := by
    rw [hplus] at hdM
    exact ((hr.coprime_iff_not_dvd.mpr hrminus).pow_left _).dvd_of_dvd_mul_left hdM
  have hfac : M.factorization r ≠ 0 := by
    intro h
    have hh := Nat.pow_succ_factorization_not_dvd hm hr
    rw [h, zero_add, pow_one] at hh
    exact hh hrM
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hfac
  change M.factorization r = a + 1 at ha
  refine ⟨r,a,hr,hr₂,hrq,?_,?_⟩
  · rw [← ha]; exact hmplus
  rw [← ha]
  exact hprim

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Finite V] {r a d : ℕ}

omit [Finite F] in
/-- On a finite vector space of dimension below `d`, a prime-power period nonzero in the field drops
by a prime factor if it divides no `q ^ i - 1` for `0 < i < d`, where `q` is the field size. -/
theorem period_drop (hr : r.Prime) (hchar : ((r ^ (a + 1) : ℕ) : F) ≠ 0)
    (hprim : ∀ i, 0 < i → i < d → ¬ r ^ (a + 1) ∣ Nat.card F ^ i - 1)
    (T : End F V) (ht : T ^ (r ^ (a + 1)) = 1) (hd : finrank F V < d) :
    T ^ (r ^ a) = 1 := by
  classical
  induction hn : finrank F V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    cases subsingleton_or_nontrivial V with
    | inl h => exact Subsingleton.elim _ _
    | inr h =>
      by_cases hi : ∀ W : Submodule F V, (∀ v ∈ W, T v ∈ W) → W ≠ ⊥ → W = ⊤
      · have hne : T ≠ 0 := by
          intro hzero
          rw [hzero, zero_pow (pow_ne_zero _ hr.ne_zero)] at ht
          exact zero_ne_one ht
        have hcard := (irreducible_algebra T hi).1 hne
        rw [Module.natCard_eq_pow_finrank (K := F) (V := V)] at hcard
        have : Fact r.Prime := ⟨hr⟩
        by_contra hbad
        have ho := orderOf_eq_prime_pow hbad ht
        exact hprim _ Module.finrank_pos hd (ho ▸ orderOf_dvd_of_pow_eq_one hcard)
      simp only [not_forall, exists_prop] at hi
      obtain ⟨W, hw, hw₀, hw₁⟩ := hi
      obtain ⟨U, hc, hu⟩ := cyclic_complement T hchar ht W hw
      have hu₁ : U ≠ ⊤ := fun he => hw₀ (by simpa [he] using hc.inf_eq_bot)
      have hfix (L : Submodule F V) (hl : ∀ v ∈ L, T v ∈ L) (hnL : L ≠ ⊤)
          (v : V) (hv : v ∈ L) : (T ^ (r ^ a)) v = v := by
        have hpow : (T.restrict hl) ^ (r ^ (a + 1)) = 1 := by
          ext w
          rw [restrict_power, ht]; rfl
        have he := ih _ (hn ▸ Submodule.finrank_lt hnL) _ hpow
          ((Submodule.finrank_lt hnL).trans hd) rfl
        rw [show v = (⟨v,hv⟩ : L).val from rfl, ← restrict_power T L hl, he]
        rfl
      apply LinearMap.ext
      intro x
      obtain ⟨v,hv,w,hw',rfl⟩ := Submodule.mem_sup.mp
        (show x ∈ W ⊔ U by rw [hc.sup_eq_top]; trivial)
      rw [map_add, hfix W hw hw₁ v hv, hfix U hu hu₁ w hw']
      rfl

omit [Finite F] in
private lemma period_on_subspace (hr : r.Prime) (hchar : ((r ^ (a + 1) : ℕ) : F) ≠ 0)
    (hprim : ∀ i, 0 < i → i < d → ¬ r ^ (a + 1) ∣ Nat.card F ^ i - 1)
    (T : End F V) (ht : T ^ (r ^ (a + 1)) = 1)
    (W : Submodule F V) (hw : ∀ v ∈ W, T v ∈ W)
    (hne : ∀ v ∈ W, (T ^ (r ^ a)) v = v → v = 0)
    (hd : finrank F W < d) : W = ⊥ := by
  have hpow : (T.restrict hw) ^ (r ^ (a + 1)) = 1 := by
    ext v
    rw [restrict_power, ht]; rfl
  have he := period_drop hr hchar hprim _ hpow hd
  apply eq_bot_iff.mpr
  intro v hv
  apply hne v hv
  exact congrArg (fun z : W => z.val) (DFunLike.congr_fun he (⟨v,hv⟩ : W)) |>
    (restrict_power T W hw _ ⟨v,hv⟩).symm.trans

omit [Finite F] in
private lemma vanish_on_long_cycles (hr : r.Prime) (hchar : ((r ^ (a + 1) : ℕ) : F) ≠ 0)
    (hprim : ∀ i, 0 < i → i < d → ¬ r ^ (a + 1) ∣ Nat.card F ^ i - 1)
    (T N : End F V) (ht : T ^ (r ^ (a + 1)) = 1) (hc : Commute N T)
    {z u : ℕ} (hnil : N ^ z = 0) (hu : 0 < u)
    (hsmall : finrank F V < d + d ∨ finrank F V < d + u)
    (hfix : ∀ v, (T ^ r ^ a) v = v → v = 0) : N ^ u = 0 := by
  have he := N.finrank_range_add_finrank_ker
  have hk (v : V) (hv : v ∈ LinearMap.ker N) : T v ∈ LinearMap.ker N := by
    change N (T v) = 0
    rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, show N v = 0 from hv, map_zero]
  have hw (v : V) (hv : v ∈ LinearMap.range N) : T v ∈ LinearMap.range N := by
    obtain ⟨w, rfl⟩ := hv
    exact ⟨T w, by rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp]⟩
  by_cases h : finrank F (LinearMap.range N) < d
  · rw [LinearMap.range_eq_bot.mp (period_on_subspace hr hchar hprim T ht _ hw
      (fun v _ => hfix v) h),zero_pow hu.ne']
  by_cases h' : finrank F (LinearMap.ker N) < d
  · have hker := period_on_subspace hr hchar hprim T ht _ hk (fun v _ => hfix v) h'
    have heq := nilpotent_detection (D := 1) (Commute.one_right N)
      (fun v hv => show v = 0 from LinearMap.ker_eq_bot.mp hker (hv.trans (map_zero N).symm)) hnil
    have hzero : N = 0 := by simpa only [one_pow, mul_one,
      mul_zero] using congrArg (fun f => N * f) heq
    rw [hzero,zero_pow hu.ne']
  have hrange : finrank F (LinearMap.range N) < u := by omega
  have htN (v : V) (_ : v ∈ LinearMap.range N) : N v ∈ LinearMap.range N := ⟨v,rfl⟩
  have hnil' : N.restrict htN ^ z = 0 := by ext v; rw [restrict_power,hnil]; rfl
  have hker := Module.End.ker_pow_le_ker_pow_finrank (N.restrict htN) z
  rw [hnil',LinearMap.ker_zero,top_le_iff,LinearMap.ker_eq_top] at hker
  have hz' := pow_eq_zero_of_le (by omega : finrank F (LinearMap.range N) ≤ u-1) hker
  apply LinearMap.ext
  intro v
  rw [← Nat.sub_add_cancel hu, pow_succ,mul_apply_eq_comp]
  exact (restrict_power N _ htN _ (⟨N v,v,rfl⟩ : LinearMap.range N)).symm.trans
    (by rw [hz'];rfl)

omit [Finite F] in
private lemma period_nilpotent (hr : r.Prime) (hchar : ((r ^ (a + 1) : ℕ) : F) ≠ 0)
    (hprim : ∀ i, 0 < i → i < d → ¬ r ^ (a + 1) ∣ Nat.card F ^ i - 1)
    (T N : End F V) (ht : T ^ (r ^ (a + 1)) = 1) (hc : Commute N T)
    {z u : ℕ} (hnil : N ^ z = 0) (hu : 0 < u) (hsmall : finrank F V < d + d ∨ finrank F V < d + u)
    (hd : finrank F V ≤ d + u) (hne : T ^ (r ^ a) ≠ 1) : N ^ u = 0 := by
  let D := T ^ r ^ a - 1
  let K := LinearMap.ker D
  let W := LinearMap.range D
  have hcT : Commute D T := ((Commute.refl T).pow_left _).sub_left (Commute.one_left _)
  have hcN : Commute D N := (hc.symm.pow_left _).sub_left (Commute.one_left _)
  have hk (S : End F V) (h : Commute D S) (v : V) (hv : v ∈ K) : S v ∈ K := by
    change D (S v) = 0
    rw [← mul_apply_eq_comp, h.eq, mul_apply_eq_comp, show D v = 0 from hv, map_zero]
  have hw (S : End F V) (h : Commute D S) (v : V) (hv : v ∈ W) : S v ∈ W := by
    obtain ⟨w,rfl⟩ := hv
    exact ⟨S w, by rw [← mul_apply_eq_comp, h.eq, mul_apply_eq_comp]⟩
  obtain ⟨L, hL, hl⟩ := cyclic_complement T hchar ht K (hk T hcT)
  have hWL : W ≤ L := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (show v ∈ K ⊔ L by rw [hL.sup_eq_top]; trivial)
    rw [map_add, show D x = 0 from hx, zero_add]
    apply L.sub_mem _ hy
    exact (restrict_power T L hl _ ⟨y,hy⟩) ▸ ((T.restrict hl ^ r ^ a) (⟨y,hy⟩ : L)).2
  have hfix (v : V) (hv : v ∈ W) (h : (T ^ r ^ a) v = v) : v = 0 :=
    Submodule.disjoint_def.mp hL.disjoint v (show D v = 0 from sub_eq_zero.mpr h) (hWL hv)
  have hdimW : d ≤ finrank F W := by
    by_contra! h
    have hW := period_on_subspace hr hchar hprim T ht W (hw T hcT) hfix h
    exact hne (sub_eq_zero.mp (LinearMap.range_eq_bot.mp hW))
  have hdim : finrank F W + finrank F K = finrank F V := D.finrank_range_add_finrank_ker
  have he : finrank F K + finrank F L = finrank F V := by
    rw [← finrank_prod, (K.prodEquivOfIsCompl L hL).finrank_eq]
  have hweq : W = L := Submodule.eq_of_le_of_finrank_eq hWL (by omega)
  have hpow (S : End F V) (B : Submodule F V) (h : ∀ v ∈ B, S v ∈ B) (i : ℕ) (hi : S ^ i = 0) :
      (S.restrict h) ^ i = 0 := by
    ext v; rw [restrict_power, hi]; rfl
  have hN₁ : N.restrict (hk N hcN) ^ u = 0 := by
    have hker := Module.End.ker_pow_le_ker_pow_finrank (N.restrict (hk N hcN)) z
    rw [hpow N K _ z hnil, LinearMap.ker_zero, top_le_iff, LinearMap.ker_eq_top] at hker
    exact pow_eq_zero_of_le (by omega : finrank F K ≤ u) hker
  have hN₂ : N.restrict (hw N hcN) ^ u = 0 := by
    refine vanish_on_long_cycles hr hchar hprim (T.restrict (hw T hcT)) _ ?_ ?_
      (hpow N W _ z hnil) hu (by omega) ?_
    · ext v; rw [restrict_power, ht]; rfl
    · change _ * _ = _ * _
      ext v
      exact DFunLike.congr_fun hc.eq v.val
    intro v hv
    apply Subtype.ext
    apply hfix v.val v.2
    rw [← restrict_power T W (hw T hcT) _ v, hv]
  apply LinearMap.ext
  intro v
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ K ⊔ W by rw [hweq, hL.sup_eq_top]; trivial)
  rw [map_add, ← restrict_power N K (hk N hcN) u ⟨x,hx⟩, hN₁,
    ← restrict_power N W (hw N hcN) u ⟨y,hy⟩, hN₂]
  simp

/-- Over `𝔽_q` of characteristic `p`, if `r ≠ p` is prime, `r ∤ q - 1` and `r ^ (a + 1)` divides no
`q ^ i - 1` for `0 < i < d`, a projective order `p ^ j * r ^ (a + 1)` cannot gain `p` when `0 < n ≤
d + p ^ j` and either `n < 2 * d` or `n < d + p ^ j`. -/
theorem wide_degree_missing {n p j : ℕ} [Fact p.Prime] [CharP F p]
    (hn : 0 < n) (hsmall : n < d + d ∨ n < d + p ^ j) (hd : n ≤ d + p ^ j)
    (hr : r.Prime) (hrp : r ≠ p) (hrq : ¬ r ∣ Nat.card Fˣ) (hpq : ¬ p ∣ Nat.card Fˣ)
    (hprim : ∀ i, 0 < i → i < d → ¬ r ^ (a + 1) ∣ Nat.card F ^ i - 1)
    (x : PSL(n, F)) (hx : orderOf x = p ^ j * r ^ (a + 1)) : Missing p x := by
  have : NeZero n := ⟨hn.ne'⟩
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  let L := linSL n F
  let m := r ^ (a + 1)
  let u := p ^ j
  let l := p ^ (j + 1)
  have hp : p.Prime := Fact.out
  have hl : l = p * u := pow_succ' p j
  have hu : 0 < u := pow_pos hp.pos _
  have hm : 0 < m := pow_pos hr.pos _
  have hl₀ : 0 < l := pow_pos hp.pos _
  intro y hy
  rw [hx, ← mul_assoc, ← pow_succ'] at hy
  obtain ⟨A,hA⟩ := QuotientGroup.mk'_surjective
    (Subgroup.center SL(n, F)) (y ^ (orderOf y / (l * m)))
  have ho : orderOf (π A) = l * m := by
    rw [show π A = _ from hA, orderOf_pow_orderOf_div (orderOf_pos y).ne' hy]
  let B := A ^ Nat.card Fˣ
  have hoB : orderOf (π B) = l * m := by
    have hc : (orderOf (π A)).Coprime (Nat.card Fˣ) := by
      rw [ho]
      exact ((hp.coprime_iff_not_dvd.mpr hpq).pow_left _).mul_left
        ((hr.coprime_iff_not_dvd.mpr hrq).pow_left _)
    unfold B
    rw [map_pow, hc.orderOf_pow, ho]
  have hpow : B ^ (l * m) = 1 := by
    have hZ : A ^ (l * m) ∈ Subgroup.center SL(n, F) := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π (A ^ _) = _
      rw [map_pow, ← ho, pow_orderOf_eq_one]
    unfold B
    rw [← pow_mul, mul_comm, pow_mul]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow,
      Matrix.SpecialLinearGroup.eq_scalar_center_equiv_rootsOfUnity ⟨_,hZ⟩,
      ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one,
      Matrix.SpecialLinearGroup.coe_one]
  let T := L B
  have ht : T ^ (l * m) = 1 := by unfold T; rw [← map_pow, hpow, map_one]
  have hL : Function.Injective L := fun _ _ h => Subtype.ext (Matrix.toLin'.injective h)
  have hlt (i : ℕ) (hi : 0 < i) (hh : T ^ i = 1) : l * m ≤ i := by
    have he : B ^ i = 1 := hL (by rw [map_pow, map_one]; exact hh)
    rw [← hoB]
    exact orderOf_le_of_pow_eq_one hi (by rw [← map_pow, he, map_one])
  have : CharP (End F (Fin n → F)) p := charP_of_injective_algebraMap' F p
  have hnil : (T ^ m - 1) ^ l = 0 := by
    unfold l
    rw [sub_pow_char_pow_of_commute p (j + 1) (Commute.one_right _), ← pow_mul, mul_comm m,
      ht, one_pow, sub_self]
  have hne : (T ^ l) ^ r ^ a ≠ 1 := by
    intro h
    rw [← pow_mul] at h
    have hr' : 0 < r ^ a := pow_pos hr.pos _
    exact (hlt _ (Nat.mul_pos hl₀ hr') h).not_gt (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right hr.one_lt (Nat.lt_succ_self a)) hl₀)
  have hch : (m : F) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff F p]
    exact fun h => hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h)).symm
  have h := period_nilpotent hr hch hprim (T ^ l) (T ^ m - 1) (by rwa [← pow_mul])
    (((Commute.refl T).pow_pow m l).sub_left (Commute.one_left _)) hnil hu (by simpa)
    (by simpa [u] using hd) hne
  unfold u at h
  rw [sub_pow_char_pow_of_commute p j (Commute.one_right _), one_pow, sub_eq_zero,
    ← pow_mul, mul_comm m] at h
  exact (hlt _ (Nat.mul_pos hu hm) h).not_gt (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self j)) hm)

/-- Under the field and prime hypotheses of `wide_degree_missing`, an order `p ^ j * r ^ (a + 1)`
with no occurrence of the prime power below degree `d` cannot gain `p` when `0 < n < 2 * d` and
`n ≤ d + p ^ j`. -/
theorem full_degree_missing {n p j : ℕ} [Fact p.Prime] [CharP F p]
    (hn : 0 < n) (hsmall : n < d + d) (hd : n ≤ d + p ^ j)
    (hr : r.Prime) (hrp : r ≠ p) (hrq : ¬ r ∣ Nat.card Fˣ) (hpq : ¬ p ∣ Nat.card Fˣ)
    (hprim : ∀ i, 0 < i → i < d → ¬ r ^ (a + 1) ∣ Nat.card F ^ i - 1)
    (x : PSL(n, F)) (hx : orderOf x = p ^ j * r ^ (a + 1)) : Missing p x :=
  wide_degree_missing hn (.inl hsmall) hd hr hrp hrq hpq hprim x hx

end EvenField

namespace Alt
open Module

variable {F V W : Type} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/-- A nondegenerate pairing that is both symmetric and alternating; used in characteristic two. -/
structure Pairing (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  form : V →ₗ[F] V →ₗ[F] F
  symm : ∀ u v, form u v = form v u
  alt : ∀ u, form u u = 0
  nondeg : ∀ u, (∀ v, form u v = 0) → u = 0

omit [FiniteDimensional F V] [CharP F 2] in
private lemma Pairing.scal (B : Pairing F V) (a : F) (u v : V) : B.form
    (a • u) v = a * B.form u v := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

omit [FiniteDimensional F V] [CharP F 2] in
private lemma Pairing.add (B : Pairing F V) (u v w : V) :
    B.form (u + v) w = B.form u w + B.form v w := by
  rw [map_add, LinearMap.add_apply]

omit [FiniteDimensional F V] [CharP F 2] in
/-- For a nondegenerate symmetric alternating pairing, split off a hyperbolic plane at a prescribed
nonzero vector. -/
lemma splitAt (B : Pairing F V) (x : V) (hx : x ≠ 0) :
    ∃ (L : Submodule F V) (C : Pairing F L) (e : ((F × F) × L) ≃ₗ[F] V),
      e ((1, 0), 0) = x ∧
      ∀ u v, B.form (e u) (e v) = (u.1.1 * v.1.2 + u.1.2 * v.1.1) + C.form u.2 v.2 := by
  classical
  have hex : ∃ y, B.form x y ≠ 0 := by by_contra! he; exact hx (B.nondeg _ he)
  obtain ⟨z,hz⟩ := hex
  let y := (B.form x z)⁻¹ • z
  have hxy : B.form x y = 1 := by unfold y; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]
  have hyx : B.form y x = 1 := (B.symm _ _).trans hxy
  let L := LinearMap.ker (B.form x) ⊓ LinearMap.ker (B.form y)
  let A : (F × F) × L →ₗ[F] V := {
    toFun u := u.1.1 • x + u.1.2 • y + u.2.val
    map_add' := by intro u v; simp only [Prod.fst_add, Prod.snd_add,
      Submodule.coe_add, add_smul]; abel
    map_smul' := by intro c u; simp [smul_add, mul_smul] }
  have hxL (v : L) : B.form x v.val = 0 := v.2.1
  have hyL (v : L) : B.form y v.val = 0 := v.2.2
  have hxA (u) : B.form x (A u) = u.1.2 := by simp [A, B.alt, hxy, hxL]
  have hyA (u) : B.form y (A u) = u.1.1 := by simp [A, B.alt, hyx, hyL]
  have ha : Function.Bijective A := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      rintro ⟨⟨a,b⟩,v⟩ h
      have hb : b = 0 := (hxA _).symm.trans ((congrArg (B.form x) h).trans (map_zero _))
      have ha : a = 0 := (hyA _).symm.trans ((congrArg (B.form y) h).trans (map_zero _))
      subst a b
      have hv : v.val = 0 := by simpa [A] using h
      rw [show v = 0 from Subtype.ext hv]
      rfl
    · intro v
      let w := v - (B.form y v • x + B.form x v • y)
      have hw : w ∈ L := by
        change B.form x w = 0 ∧ B.form y w = 0
        simp [w, B.alt, hxy, hyx]
      exact ⟨((B.form y v, B.form x v), ⟨w,hw⟩), by simp [A,w]⟩
  let e := LinearEquiv.ofBijective A ha
  let C : Pairing F L := {
    form := B.form.compl₁₂ L.subtype L.subtype
    symm := fun u v => B.symm u.val v.val
    alt := fun u => B.alt u.val
    nondeg := by
      intro u hu
      apply Subtype.ext
      apply B.nondeg
      intro v
      obtain ⟨a, rfl⟩ := ha.surjective v
      change B.form u.val (a.1.1 • x + a.1.2 • y + a.2.val) = 0
      rw [map_add, map_add, map_smul, map_smul, B.symm _ x, B.symm _ y, hxL, hyL,
        smul_zero, smul_zero, zero_add, zero_add]
      exact hu a.2 }
  refine ⟨L,C,e, by simp [e, A], ?_⟩
  intro u v
  change B.form (u.1.1 • x + u.1.2 • y + u.2.val) (A v) =
    _ + B.form u.2.val v.2.val
  rw [B.add, B.add, B.scal, B.scal, hxA, hyA]
  congr 1
  change B.form u.2.val (v.1.1 • x + v.1.2 • y + v.2.val) = _
  rw [map_add, map_add, map_smul, map_smul, B.symm _ x, B.symm _ y, hxL, hyL,
    smul_zero, smul_zero, zero_add, zero_add]

omit [CharP F 2] in
private lemma isometry (B : Pairing F V) (C : Pairing F W) (hd : finrank F V = finrank F W) :
    ∃ e : V ≃ₗ[F] W, ∀ x y, C.form (e x) (e y) = B.form x y := by
  classical
  induction hn : finrank F V using Nat.strong_induction_on generalizing V W with
  | ind n ih =>
    by_cases h : finrank F V = 0
    · have : Subsingleton V := Module.finrank_zero_iff.mp h
      have : Subsingleton W := Module.finrank_zero_iff.mp (hd.symm.trans h)
      exact ⟨LinearEquiv.ofSubsingleton V W, fun x y => by rw [Subsingleton.elim x y, C.alt, B.alt]⟩
    have : Nontrivial V := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero h)
    have : Nontrivial W := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero (hd ▸ h))
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    obtain ⟨y,hy⟩ := exists_ne (0 : W)
    obtain ⟨L,B',e,_,he⟩ := splitAt B x hx
    obtain ⟨M,C',f,_,hf⟩ := splitAt C y hy
    have heq := e.finrank_eq
    have hfq := f.finrank_eq
    simp only [finrank_prod, finrank_self] at heq hfq
    obtain ⟨g,hg⟩ := ih (finrank F L) (by omega) B' C' (by omega) rfl
    let z := (LinearEquiv.refl F (F × F)).prodCongr g
    refine ⟨e.symm.trans (z.trans f), ?_⟩
    intro x y
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hf, he]
    exact congrArg ((u.1.1 * v.1.2 + u.1.2 * v.1.1) + ·) (hg u.2 v.2)

variable {E : Type} [Field E] [Algebra F E]

omit [CharP F 2] in
private lemma functional {v : E} (hv : v ≠ 0) : ∃ ℓ : E →ₗ[F] F, ℓ v = 1 := by
  let j : F →ₗ[F] E := (LinearMap.id : F →ₗ[F] F).smulRight v
  have h : Function.Injective j := smul_left_injective F hv
  obtain ⟨ℓ,hl⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  have h₁ : ℓ ((1 : F) • v) = 1 := DFunLike.congr_fun hl 1
  rw [one_smul] at h₁
  exact ⟨ℓ,h₁⟩

private lemma field_pairing (s : E ≃ₐ[F] E) (h₂ : ∀ v, s (s v) = v) (hne : s ≠ 1) :
    ∃ B : Pairing F E, ∀ t : E, t * s t = 1 → ∀ u v, B.form (t * u) (t * v) = B.form u v := by
  have : CharP E 2 := charP_of_injective_algebraMap' F 2
  have hex : ∃ v, v + s v ≠ 0 := by
    by_contra! h
    apply hne
    apply AlgEquiv.ext
    intro v
    apply add_left_cancel (a := v)
    exact (h v).trans (by change 0 = v + v; rw [CharTwo.add_self_eq_zero])
  obtain ⟨v, hv⟩ := hex
  obtain ⟨ℓ, hℓ⟩ := functional (F := F) hv
  let B : Pairing F E := {
    form := {
      toFun x := {
        toFun y := ℓ (x * s y + y * s x)
        map_add' y z := by rw [map_add s, mul_add, add_mul, add_add_add_comm, map_add ℓ]
        map_smul' c y := by rw [map_smul, mul_smul_comm, smul_mul_assoc,
          ← smul_add, map_smul]; rfl }
      map_add' x y := by
        ext z
        change ℓ ((x+y)*s z + z*s (x+y)) = ℓ (x*s z + z*s x) + ℓ (y*s z + z*s y)
        rw [map_add s, mul_add, add_mul, add_add_add_comm, map_add ℓ]
      map_smul' c y := by
        ext z
        change ℓ ((c • y)*s z + z*s (c • y)) = c • ℓ (y*s z + z*s y)
        rw [map_smul, mul_smul_comm, smul_mul_assoc, ← smul_add, map_smul] }
    symm := fun x y => congrArg ℓ (add_comm _ _)
    alt := fun x => by
      change ℓ (x * s x + x * s x) = 0
      rw [CharTwo.add_self_eq_zero, map_zero]
    nondeg := by
      intro x h
      by_contra hx
      let y := s (x⁻¹ * v)
      have heq : x * s y = v := by unfold y; rw [h₂, mul_inv_cancel_left₀ hx]
      have heq' : y * s x = s v := by rw [← heq, map_mul, h₂, mul_comm]
      have h' : ℓ (x * s y + y * s x) = 0 := h y
      rw [heq, heq', hℓ] at h'
      exact one_ne_zero h' }
  refine ⟨B, ?_⟩
  intro t ht x y
  change ℓ (t*x * s (t*y) + t*y * s (t*x)) = ℓ (x*s y + y*s x)
  rw [map_mul, map_mul, mul_mul_mul_comm t x, mul_mul_mul_comm t y, ht, one_mul, one_mul]

variable [Finite F] {n b : ℕ}

/-- In positive even dimension over a finite field of characteristic two, a nondegenerate
alternating pairing has an isometry of odd prime-power order dividing no `q ^ i - 1` for positive
`i` below the dimension, where `q` is the field size. -/
theorem long_isometry (k : ℕ) (hk : 0 < k) (hF : Nat.card F = 2 ^ k)
    (B : Pairing F V) (hb : 0 < b) (hd : finrank F V = 2 * b) :
    ∃ r a : ℕ, r.Prime ∧ r ≠ 2 ∧ ¬ r ∣ Nat.card Fˣ ∧
    (∀ i, 0 < i → i < 2 * b → ¬ r ^ (a + 1) ∣ Nat.card F ^ i - 1) ∧
    ∃ T : End F V, T ^ (r ^ (a + 1)) = 1 ∧ T ^ (r ^ a) ≠ 1 ∧
      ∀ u v, B.form (T u) (T v) = B.form u v := by
  classical
  have hq : 2 ∣ Nat.card F := hF.symm ▸ dvd_pow_self 2 hk.ne'
  obtain ⟨r, a, hr, hr₂, hrq, hdiv, hp⟩ := primitive_power_plus Finite.one_lt_card hq hb
  have hn : 0 < 2 * b := by omega
  let _ : Algebra (ZMod 2) F := ZMod.algebra _ _
  have hf₂ : finrank (ZMod 2) F = k := by
    exact Nat.pow_right_injective (by decide :
      1 < 2) ((FiniteField.pow_finrank_eq_natCard 2 F).trans hF)
  let E := GaloisField 2 (k * (2*b))
  have hin : finrank (ZMod 2) F ∣ finrank (ZMod 2) E := by
    rw [hf₂, GaloisField.finrank 2 (Nat.mul_pos hk hn).ne']; exact dvd_mul_right _ _
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hin
  let _ := ι.toRingHom.toAlgebra
  have : IsScalarTower (ZMod 2) F E := IsScalarTower.of_algebraMap_eq (fun x => (ι.commutes x).symm)
  have he : finrank F E = 2*b := by
    have he' := finrank_mul_finrank (ZMod 2) F E
    rw [hf₂, GaloisField.finrank 2 (Nat.mul_pos hk hn).ne'] at he'
    exact Nat.eq_of_mul_eq_mul_left hk he'
  let _ := Fintype.ofFinite F
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  let s := φ ^ b
  have hord : orderOf φ = 2*b := (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F E).trans he
  have hs : s ≠ 1 := pow_ne_one_of_lt_orderOf hb.ne' (by omega)
  have hss : s * s = 1 := by
    unfold s; rw [← pow_add, ← two_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp hord.dvd
  obtain ⟨C,hC⟩ := field_pairing (F := F) s (fun v => DFunLike.congr_fun hss v) hs
  obtain ⟨e, heq⟩ := isometry B C (hd.trans he.symm)
  obtain ⟨y,hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have hdv : r ^ (a + 1) ∣ orderOf y := by
    rw [hy, Nat.card_units, Module.natCard_eq_pow_finrank (K := F) (V := E), he, mul_comm 2,
      pow_mul, sq]
    have h1 : 0 < Nat.card F ^ b := pow_pos Nat.card_pos _
    have he' : Nat.card F ^ b * Nat.card F ^ b - 1 = (Nat.card F ^ b - 1) *
      (Nat.card F ^ b + 1) := by
      rw [Nat.sub_mul, Nat.mul_add, mul_one, one_mul]; omega
    exact he' ▸ dvd_mul_of_dvd_right hdiv _
  let z := y ^ (orderOf y / r ^ (a + 1))
  have hz : orderOf z = r ^ (a + 1) := orderOf_pow_orderOf_div (orderOf_pos y).ne' hdv
  have hzs : z.val * s z.val = 1 := by
    have hs' : s z.val = z.val ^ (Nat.card F ^ b) := by
      rw [show s = φ ^ b from rfl, AlgEquiv.coe_pow]
      simp only [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, pow_iterate,
        Nat.card_eq_fintype_card]
    rw [hs', ← pow_succ', ← Units.val_pow_eq_pow_val,
      orderOf_dvd_iff_pow_eq_one.mp (hz.symm ▸ hdiv), Units.val_one]
  let L := (e.symm.conjAlgEquiv F).toAlgHom.comp (Algebra.lmul F E)
  have hi : Function.Injective L := (e.symm.conjAlgEquiv F).injective.comp Algebra.lmul_injective
  refine ⟨r,a,hr,hr₂,by rwa [Nat.card_units],hp,L z.val,?_,?_,?_⟩
  · rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hz, pow_orderOf_eq_one, Units.val_one, map_one]
  · intro hx
    rw [← map_pow, ← map_one L] at hx
    have hzx : z ^ (r ^ a) = 1 := Units.ext (hi hx)
    have hl := orderOf_le_of_pow_eq_one (pow_pos hr.pos a) hzx
    rw [hz] at hl
    exact hl.not_gt (Nat.pow_lt_pow_right hr.one_lt (Nat.lt_succ_self _))
  intro u v
  rw [← heq, ← heq u v]
  change C.form (e (e.symm (z.val * e u))) (e (e.symm (z.val * e v))) = _
  rw [e.apply_symm_apply, e.apply_symm_apply, hC z.val hzs]

open Matrix.SpecialLinearGroup

/-- If `x ^ m = 1` with `m` odd and `f : G → ZMod 2` agrees at inverse powers of `x`, a zero sum
over the first `m` powers gives `f 1 = 0`. -/
lemma cancel_odd {G : Type} [Group G] (x : G) (m : ℕ) (hm : Odd m) (hx : x ^ m = 1)
    (f : G → ZMod 2) (hs : ∀ i : ℕ, f ((x ^ i)⁻¹) = f (x ^ i))
    (hzero : (∑ i ∈ Finset.range m, f (x ^ i)) = 0) : f 1 = 0 := by
  obtain ⟨a,rfl⟩ := hm
  rw [Finset.sum_range_succ', pow_zero] at hzero
  have hsum : (∑ i ∈ Finset.range (2 * a), f (x ^ (i+1))) = 0 := by
    rw [two_mul, Finset.sum_range_add]
    have he : (∑ i ∈ Finset.range a, f (x ^ (a+i+1))) =
        ∑ i ∈ Finset.range a, f (x ^ (i+1)) := by
      rw [← Finset.sum_range_reflect (fun i => f (x ^ (i+1))) a]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [← hs (a+i+1)]
      congr 1
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, show a + i + 1 + (a - 1 - i + 1) = 2*a+1 by omega, hx]
    rw [he, CharTwo.add_self_eq_zero]
  rwa [hsum, zero_add] at hzero

omit [Finite F] in
/-- The self-pairing formula for the dot product, by `CharTwo.sum_mul_self`. -/
lemma dot_sum (x : Fin n → F) : dotProduct x x = (∑ i, x i) ^ 2 :=
  (CharTwo.sum_mul_self _ _).symm.trans (sq _).symm

/-- The coordinate sum as a linear functional. -/
noncomputable abbrev total (F : Type) [Field F] (n : ℕ) : (Fin n → F) →ₗ[F] F :=
  (∑ i : Fin n, (LinearMap.proj i : (Fin n → F) →ₗ[F] F)).copy (fun x => ∑ i, x i)
    (by funext x; simp [LinearMap.sum_apply])

omit [Finite F] in
private lemma total_one (hn : Odd n) : total F n 1 = 1 := by
  change (∑ _ : Fin n, (1 : F)) = 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  obtain ⟨l,rfl⟩ := hn
  rw [two_mul, Nat.cast_add, Nat.cast_add, CharTwo.add_self_eq_zero, zero_add, Nat.cast_one]

omit [Finite F] in
/-- In odd dimension and characteristic two, the all-ones line splits off from the dot product,
leaving a nondegenerate alternating pairing. -/
lemma dot_decomp (p₁ : Odd n) :
    ∃ (L : Submodule F (Fin n → F)) (_ : finrank F L + 1 = n) (B : Pairing F L)
      (e : (L × F) ≃ₗ[F] (Fin n → F)),
      e (0, 1) = 1 ∧ ∀ u v, dotProduct (e u) (e v) = B.form u.1 v.1 + u.2 * v.2 := by
  let s := total F n
  have h1 : s 1 = 1 := total_one p₁
  let L := LinearMap.ker s
  let A : L × F →ₗ[F] (Fin n → F) := {
    toFun u := u.1.val + u.2 • (1 : Fin n → F)
    map_add' := by intro u v; simp [add_smul]; abel
    map_smul' := by intro c u; simp [smul_add, mul_smul] }
  have hA (u : L × F) : s (A u) = u.2 := by
    change s (u.1.val + u.2 • 1) = _
    rw [map_add, map_smul, h1, show s u.1.val = 0 from u.1.2, zero_add, smul_eq_mul, mul_one]
  have ha : Function.Bijective A := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      rintro ⟨x,c⟩ h
      have he : c = 0 := (hA _).symm.trans ((congrArg s h).trans (map_zero _))
      subst c
      have hx : x.val = 0 := by simpa [A] using h
      rw [show x = 0 from Subtype.ext hx]; rfl
    intro v
    have hh : v - s v • (1 : Fin n → F) ∈ L := by
      change s _ = 0
      rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self]
    exact ⟨(⟨_,hh⟩,s v), sub_add_cancel _ _⟩
  let e := LinearEquiv.ofBijective A ha
  have hdim := e.finrank_eq
  rw [finrank_prod, finrank_self, finrank_pi, Fintype.card_fin] at hdim
  have hzero (u : L) : dotProduct u.val 1 = 0 := by
    simpa [dotProduct] using (show (∑ i, u.val i) = 0 from u.2)
  let B : Pairing F L := {
    form := (dotProductBilin (m := Fin n) (A := F) F F).compl₁₂ L.subtype L.subtype
    symm := fun u v => dotProduct_comm u.val v.val
    alt := fun u => by
      change dotProduct u.val u.val = 0
      rw [dot_sum, show (∑ i, u.val i) = 0 from u.2]; simp
    nondeg := by
      intro u hu
      apply Subtype.ext
      apply dotProduct_eq_zero
      intro y
      obtain ⟨v,rfl⟩ := ha.surjective y
      change dotProduct u.val (v.1.val + v.2 • 1) = 0
      rw [dotProduct_add, dotProduct_smul, hzero, smul_zero, add_zero]
      exact hu v.1 }
  refine ⟨L, hdim, B, e, by simp [e, A], ?_⟩
  intro u v
  change dotProduct (u.1.val + u.2 • 1) (v.1.val + v.2 • 1) =
    dotProduct u.1.val v.1.val + _
  have hone : dotProduct (1 : Fin n → F) 1 = 1 := by
    simpa [dotProduct] using (show (∑ _ : Fin n, (1 : F)) = 1 from h1)
  rw [add_dotProduct, dotProduct_add, dotProduct_smul, hzero, smul_zero, add_zero,
    smul_dotProduct, dotProduct_add, dotProduct_comm 1 v.1.val, hzero, zero_add,
    dotProduct_smul, hone, smul_eq_mul, smul_eq_mul, mul_one]

end Alt

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder

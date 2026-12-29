/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Spectral
import MathlibExt.NumberTheory.PrimitiveDivisor

/-!
# Orders with two primitive degrees

Let `r` and `s` be primitive primes for coprime degrees `d` and `w`, both at least two, over a
finite field of characteristic `p`. If `r` and `s` differ from `p`, a projective special linear
group in dimension `d + w + 1` has no element of order divisible by `p * r * s` whenever it
contains an element of order `r * s` (`missing`).
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.TwoBlocks

open Module

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [Finite V] {d w q r s p n : ℕ}

/-- A prime divisor of `q ^ d - 1` of first degree `d ≥ 2`. -/
structure Degree (q d r : ℕ) : Prop where
  prime : r.Prime
  large : 2 ≤ d
  divides : r ∣ q^d-1
  first : ∀ i, 0 < i → i < d → ¬ r ∣ q^i-1

private lemma Degree.divisor (h : Degree q d r) {m : ℕ} (hr : r ∣ q ^ m - 1) : d ∣ m := by
  have hg := Nat.dvd_gcd h.divides hr
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  have hd : 0 < d := by have := h.large; omega
  have hl := Nat.gcd_le_left m hd
  have he : d.gcd m = d := hl.eq_or_lt.resolve_right
    (fun hlt => h.first _ (Nat.gcd_pos_of_pos_left m hd) hlt hg)
  exact he ▸ Nat.gcd_dvd_right d m

/-- A primitive prime of degree at least two is coprime to `q - 1` for the base `q`. -/
lemma Degree.coprime (h : Degree q d r) : r.Coprime (q - 1) := by
  rw [h.prime.coprime_iff_not_dvd]
  simpa using h.first 1 (by decide) h.large

private lemma Degree.primitive (h : Degree q d r) :
    IntegerSequence.IsPrimitivePrimeDivisor (fun i => ((q ^ i - 1 : ℕ) : ℤ)) d r := by
  refine ⟨h.prime, le_trans (by decide : 1 ≤ 2) h.large, h.prime.two_le, ?_, ?_⟩
  · exact Int.natCast_dvd_natCast.mpr h.divides
  · intro i hi hd
    exact fun hdiv => h.first i hi hd (Int.natCast_dvd_natCast.mp hdiv)

/-- For the same base `q`, distinct primitive degrees require different primes. -/
lemma Degree.neq (h : Degree q d r) (g : Degree q w s) (hn : d ≠ w) : r ≠ s := by
  intro he; subst s
  exact hn (IntegerSequence.IsPrimitivePrimeDivisor.unique h.primitive g.primitive)

omit [Finite F] in
private lemma dim_one (h : Degree (Nat.card F) d r) (T : End F V) (ht : T ^ r = 1)
    (hc : (r : F) ≠ 0) (hd : finrank F V < d) : T = 1 := by
  simpa using period_drop (a := 0) h.prime (by simpa using hc) (by simpa using h.first)
    T (by simpa using ht) hd

omit [Finite F] [FiniteDimensional F V] [Finite V] in
private lemma glue {T : End F V} {W U : Submodule F V} {m : ℕ}
    (hw : ∀ v ∈ W, T v ∈ W) (hu : ∀ v ∈ U, T v ∈ U) (h : IsCompl W U)
    (hw' : T.restrict hw ^ m = 1) (hu' : T.restrict hu ^ m = 1) : T ^ m = 1 := by
  apply LinearMap.ext; intro v
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (show v ∈ W ⊔ U by rw [h.sup_eq_top];trivial)
  rw [map_add, ← restrict_power T W hw m ⟨a,ha⟩, ← restrict_power T U hu m ⟨b,hb⟩,hw',hu']; rfl

omit [Finite F] in
private lemma both (h : Degree (Nat.card F) d r) (g : Degree (Nat.card F) w s)
    (cop : d.Coprime w) (hr : (r : F) ≠ 0) (hs : (s : F) ≠ 0) (T : End F V)
    (ht : T ^ (r * s) = 1) (hr' : T ^ s ≠ 1) (hs' : T ^ r ≠ 1) : d + w ≤ finrank F V := by
  classical
  have hd := h.large; have hw := g.large
  have hchar : ((r*s:ℕ):F) ≠ 0 := by rw [Nat.cast_mul]; exact mul_ne_zero hr hs
  induction he : finrank F V using Nat.strong_induction_on generalizing V with
  | ind m ih =>
    have : Nontrivial V := by
      by_contra! h
      exact hr' (Subsingleton.elim _ _)
    by_cases hi : ∀ W : Submodule F V, (∀ v ∈ W, T v ∈ W) → W ≠ ⊥ → W = ⊤
    · have hne : T ≠ 0 := by
        intro hz; rw [hz,zero_pow (Nat.mul_ne_zero h.prime.ne_zero g.prime.ne_zero)] at ht
        exact zero_ne_one ht
      have hc := (irreducible_algebra T hi).1 hne
      rw [Module.natCard_eq_pow_finrank (K := F) (V := V)] at hc
      have hm : 0 < m := he ▸ Module.finrank_pos
      have hdiv (a b : ℕ) (ha : a.Prime) (hab : T^(b*a) = 1) (hn : T^b ≠ 1) :
          a ∣ Nat.card F ^ m - 1 := by
        have : Fact a.Prime := ⟨ha⟩
        rw [← he,← orderOf_eq_prime (by rwa [← pow_mul] : (T^b)^a = 1) hn,
          orderOf_dvd_iff_pow_eq_one,
          ← pow_mul, mul_comm b, pow_mul, hc, one_pow]
      have hdm := h.divisor (hdiv r s h.prime (by rwa [mul_comm]) hr')
      have hwm := g.divisor (hdiv s r g.prime ht hs')
      exact le_trans (by nlinarith : d+w ≤ d*w) (Nat.le_of_dvd hm
        (cop.mul_dvd_of_dvd_of_dvd hdm hwm))
    simp only [not_forall,exists_prop] at hi
    obtain ⟨W,hW,hW₀,hW₁⟩ := hi
    obtain ⟨U,hc,hU⟩ := cyclic_complement T hchar ht W hW
    have hU₁ : U ≠ ⊤ := fun he => hW₀ (by simpa [he] using hc.inf_eq_bot)
    have hdim : finrank F W + finrank F U = m := by
      rw [← finrank_prod,(W.prodEquivOfIsCompl U hc).finrank_eq,he]
    have one (L : Submodule F V) (hL : ∀ v ∈ L, T v ∈ L) (hlt : L ≠ ⊤) :
        (T.restrict hL ^ s ≠ 1 → d ≤ finrank F L) ∧ (T.restrict hL ^ r ≠ 1 → w ≤ finrank F L) ∧
        (T.restrict hL ^ s ≠ 1 → T.restrict hL ^ r ≠ 1 → d+w ≤ finrank F L) := by
      have htl := period_restrict T L hL ht
      refine ⟨fun hne => le_of_not_gt fun hx => hne (dim_one h _ ?_ hr hx),
        fun hne => le_of_not_gt fun hx => hne (dim_one g _ ?_ hs hx),
        fun hr hs => ih _ (he ▸ Submodule.finrank_lt hlt) _ htl hr hs rfl⟩
      · rwa [← pow_mul,mul_comm s]
      rwa [← pow_mul]
    obtain ⟨a,b,c⟩ := one W hW hW₁
    obtain ⟨i,j,k⟩ := one U hU hU₁
    have hrr : T.restrict hW ^ s ≠ 1 ∨ T.restrict hU ^ s ≠ 1 := by
      by_contra! hh; exact hr' (glue hW hU hc hh.1 hh.2)
    have hss : T.restrict hW ^ r ≠ 1 ∨ T.restrict hU ^ r ≠ 1 := by
      by_contra! hh; exact hs' (glue hW hU hc hh.1 hh.2)
    rcases hrr with hrr | hrr <;> rcases hss with hss | hss
    · have := c hrr hss; omega
    · have := a hrr; have := j hss; omega
    · have := i hrr; have := b hss; omega
    · have := k hrr hss; omega

omit [Finite F] in
private lemma no_line (h : Degree (Nat.card F) d r) (g : Degree (Nat.card F) w s)
    (cop : d.Coprime w) (hr : (r : F) ≠ 0) (hs : (s : F) ≠ 0) (T : End F V)
    (ht : T ^ (r * s) = 1) (hr' : T ^ s ≠ 1) (hs' : T ^ r ≠ 1) (hd : finrank F V ≤ d + w)
    (L : Submodule F V) (hL : ∀ v ∈ L, T v ∈ L) (hl : finrank F L = 1) : False := by
  have hchar : ((r*s:ℕ):F) ≠ 0 := by rw [Nat.cast_mul]; exact mul_ne_zero hr hs
  obtain ⟨U,hc,hU⟩ := cyclic_complement T hchar ht L hL
  have hdim : finrank F L + finrank F U = finrank F V := by
    rw [← finrank_prod,(L.prodEquivOfIsCompl U hc).finrank_eq]
  have htl := period_restrict T L hL ht
  have hr₀ : T.restrict hL ^ s = 1 := dim_one h _ (by rwa [← pow_mul,
    mul_comm s]) hr (by have := h.large; omega)
  have hs₀ : T.restrict hL ^ r = 1 := dim_one g _ (by rwa [← pow_mul]) hs
    (by have := g.large; omega)
  have hdim' := both h g cop hr hs _ (period_restrict T U hU ht)
    (fun h => hr' (glue hL hU hc hr₀ h)) (fun h => hs' (glue hL hU hc hs₀ h))
  omega

omit [Finite F] in
private lemma bound_nilpotent [Fact p.Prime] [CharP F p] [Nontrivial V]
    (h : Degree (Nat.card F) d r) (g : Degree (Nat.card F) w s)
    (cop : d.Coprime w) (hr : (r : F) ≠ 0) (hs : (s : F) ≠ 0) (T N : End F V)
    (ht : T ^ (r * s) = 1) (hr' : T ^ s ≠ 1) (hs' : T ^ r ≠ 1) (hn : finrank F V ≤ d + w + 1)
    (hc : Commute N T) (hz : N ^ p = 0) : N = 0 := by
  by_contra hne
  let K := LinearMap.ker N
  have hk (v) (hv : v ∈ K) : T v ∈ K := by
    change N (T v) = 0
    rw [← mul_apply_eq_comp,hc.eq,mul_apply_eq_comp,show N v = 0 from hv,map_zero]
  have hkt := period_restrict T K hk ht
  have hdet (m : ℕ) (hm : T.restrict hk ^ m = 1) : T ^ m = 1 := by
    have : CharP (End F V) p := charP_of_injective_algebraMap' F p
    have hnil : (T^m-1)^p = 0 := by
      refine nilpotent_detection ((hc.pow_right m).sub_right (Commute.one_right N)) ?_ hz
      intro v hv
      rw [LinearMap.sub_apply,one_apply_eq_self,sub_eq_zero,
        ← restrict_power T K hk m ⟨v,hv⟩,hm]; rfl
    rw [sub_pow_char_of_commute p (Commute.one_right _),one_pow,sub_eq_zero] at hnil
    have hrp : ¬ p ∣ r := mt (CharP.cast_eq_zero_iff F p r).mpr hr
    have hsp : ¬ p ∣ s := mt (CharP.cast_eq_zero_iff F p s).mpr hs
    have hp := (Fact.out : p.Prime)
    have hco := hp.coprime_iff_not_dvd.mpr (hp.not_dvd_mul hrp hsp)
    exact (pow_eq_one_iff_of_coprime hco).mp ⟨hnil,by rw [← pow_mul,mul_comm m,pow_mul,ht,one_pow]⟩
  have h₁ : T.restrict hk ^ s ≠ 1 := fun h => hr' (hdet s h)
  have h₂ : T.restrict hk ^ r ≠ 1 := fun h => hs' (hdet r h)
  have hd := both h g cop hr hs _ hkt h₁ h₂
  let W := LinearMap.range N
  have hw : 0 < finrank F W := Nat.pos_of_ne_zero (fun he => hne
    (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)))
  have hdim : finrank F W + finrank F K = finrank F V := N.finrank_range_add_finrank_ker
  have hW : finrank F W = 1 := by omega
  have hwN (v) (_ : v ∈ W) : N v ∈ W := ⟨v,rfl⟩
  have hN : N.restrict hwN ^ p = 0 := by ext v; rw [restrict_power,hz]; rfl
  have he := Module.End.ker_pow_le_ker_pow_finrank (N.restrict hwN) p
  rw [hN,LinearMap.ker_zero,top_le_iff,LinearMap.ker_eq_top,hW,pow_one] at he
  have hWK : W ≤ K := by
    intro v hv
    change N v = 0
    exact congrArg Subtype.val (DFunLike.congr_fun he (⟨v,hv⟩ : W))
  have hT (v) (hv : v ∈ W.submoduleOf K) : T.restrict hk v ∈ W.submoduleOf K := by
    obtain ⟨u,hu⟩ := (show v.val ∈ W from hv)
    change T v.val ∈ W
    rw [← hu]; exact ⟨T u,by rw [← mul_apply_eq_comp,hc.eq,mul_apply_eq_comp]⟩
  exact no_line h g cop hr hs _ hkt h₁ h₂ (by omega) _ hT
    ((Submodule.submoduleOfEquivOfLe hWK).finrank_eq.trans hW)

/-- Over a finite field of characteristic `p`, primitive primes `r, s` different from `p` of coprime
degrees `d, w ≥ 2` exclude an extra factor of `p` for an order `r * s` in dimension `d + w + 1`. -/
theorem missing [Fact p.Prime] [CharP F p]
    (h : Degree (Nat.card F) d r) (g : Degree (Nat.card F) w s) (cop : d.Coprime w)
    (hr : r ≠ p) (hs : s ≠ p) (hn : n = d + w + 1) (x : PSL(n, F)) (hx : orderOf x = r * s) :
    Missing p x := by
  have : NeZero n := ⟨by omega⟩
  let M := p*(r*s)
  have hp := (Fact.out : p.Prime)
  have hpr : ¬p ∣ r := fun hd => hr ((Nat.prime_dvd_prime_iff_eq hp h.prime).mp hd).symm
  have hps : ¬p ∣ s := fun hd => hs ((Nat.prime_dvd_prime_iff_eq hp g.prime).mp hd).symm
  have hrs : 0 < r*s := Nat.mul_pos h.prime.pos g.prime.pos
  have hm : 0 < M := Nat.mul_pos hp.pos hrs
  have hsep : Nat.Coprime M (Nat.card Fˣ) := by
    rw [Nat.card_units]
    have hc : ¬ p ∣ Nat.card F-1 := by
      intro h'
      have hq : p ∣ Nat.card F := by
        let : Algebra (ZMod p) F := ZMod.algebra _ _
        have hpos : 0 < finrank (ZMod p) F := Module.finrank_pos
        rw [← FiniteField.pow_finrank_eq_natCard p F]; exact dvd_pow_self _ hpos.ne'
      have hz := Nat.dvd_sub hq h'
      rw [show Nat.card F - (Nat.card F-1) = 1 by have := Nat.card_pos (α := F); omega] at hz
      exact hp.not_dvd_one hz
    exact (hp.coprime_iff_not_dvd.mpr hc).mul_left (h.coprime.mul_left g.coprime)
  intro y hy
  rw [hx] at hy
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  obtain ⟨A,hA⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(n, F)) (y ^ (orderOf y / M))
  have ho : orderOf (π A) = M := by
    rw [show π A = _ from hA, orderOf_pow_orderOf_div (orderOf_pos y).ne' hy]
  let B := A ^ Nat.card Fˣ
  have hb : orderOf (π B) = M := by
    unfold B; rw [map_pow, Nat.Coprime.orderOf_pow (by rw [ho];exact hsep),ho]
  have hB : B^M = 1 := by
    have hz : A^M ∈ Subgroup.center SL(n, F) := (QuotientGroup.eq_one_iff _).mp (by
      change π (A^M) = 1; rw [map_pow,← ho,pow_orderOf_eq_one])
    unfold B; rw [← pow_mul,mul_comm,pow_mul]; apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow,
      Matrix.SpecialLinearGroup.eq_scalar_center_equiv_rootsOfUnity ⟨_,hz⟩,
      ← map_pow,← Units.val_pow_eq_pow_val,pow_card_eq_one',Units.val_one,
        map_one,Matrix.SpecialLinearGroup.coe_one]
  let L := linSL n F
  have hi : Function.Injective L := fun _ _ h => Subtype.ext (Matrix.toLin'.injective h)
  let U := L B
  have hu : U^M = 1 := by unfold U; rw [← map_pow,hB,map_one]
  have hne (t : ℕ) (ht : 0 < t) (hlt : t < M) : U^t ≠ 1 := by
    intro he
    have h₀ : B^t = 1 := hi (by rw [map_pow,map_one];exact he)
    have h₁ : (π B)^t = 1 := by rw [← map_pow,h₀,map_one]
    exact hlt.not_ge (hb ▸ orderOf_le_of_pow_eq_one ht h₁)
  have hn₀ := hne (r*s) hrs (by simpa [M] using Nat.mul_lt_mul_of_pos_right hp.one_lt hrs)
  have hne₁ : (U^p)^s ≠ 1 := by
    rw [← pow_mul]
    exact hne _ (Nat.mul_pos hp.pos g.prime.pos) (Nat.mul_lt_mul_of_pos_left
      (by simpa using Nat.mul_lt_mul_of_pos_right h.prime.one_lt g.prime.pos) hp.pos)
  have hne₂ : (U^p)^r ≠ 1 := by
    rw [← pow_mul]
    exact hne _ (Nat.mul_pos hp.pos h.prime.pos) (Nat.mul_lt_mul_of_pos_left
      (by simpa using Nat.mul_lt_mul_of_pos_left g.prime.one_lt h.prime.pos) hp.pos)
  have : CharP (End F (Fin n → F)) p := charP_of_injective_algebraMap' F p
  apply hn₀
  apply sub_eq_zero.mp
  refine bound_nilpotent (p := p) h g cop (mt (CharP.cast_eq_zero_iff F p r).mp hpr)
    (mt (CharP.cast_eq_zero_iff F p s).mp hps) (U^p) (U^(r*s)-1) (by rw [← pow_mul]; exact hu)
    hne₁ hne₂ (by simp [hn]) (((Commute.refl U).pow_pow _ _).sub_left (Commute.one_left _)) ?_
  rw [sub_pow_char_of_commute p (Commute.one_right _),one_pow,← pow_mul,mul_comm _ p,hu,sub_self]

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.TwoBlocks

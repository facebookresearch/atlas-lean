/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DecimalAdicDecomposition
public import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic
namespace MetaMathlibExt
open MathlibExt.NumberTheory
private instance decCubeFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
private lemma prime25 {p : ℕ} (hp : p = 2 ∨ p = 5) : p.Prime :=
    hp.elim (· ▸ by decide) (· ▸ by decide)
private lemma unitBij {p k : ℕ} (hp : p = 2 ∨ p = 5) :
    Function.Bijective (fun u : (ZMod (p ^ k))ˣ => u ^ 3) := by
  have prime : Fact p.Prime := ⟨prime25 hp⟩
  apply Nat.Coprime.pow_left_bijective
  have nz : NeZero (p ^ k) := ⟨pow_ne_zero _ prime.out.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.totient_prime_pow_succ prime.out]
    exact Nat.Coprime.mul_left ((hp.elim (· ▸ by decide) (· ▸ by decide) : p.Coprime 3).pow_left k)
      (hp.elim (· ▸ by decide) (· ▸ by decide))
private lemma rootUnit {p k a : ℕ} (hp : p = 2 ∨ p = 5) (ha : ¬p ∣ a) :
    ∃ v < p ^ k, ∀ w : ℕ, w ^ 3 ≡ a [MOD p ^ k] ↔ w ≡ v [MOD p ^ k] := by
  have pr := prime25 hp
  have nz : NeZero (p ^ k) := ⟨pow_ne_zero _ pr.ne_zero⟩
  have ua : IsUnit (a : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime ..).mpr
    ((pr.coprime_iff_not_dvd.mpr ha).symm.pow_right _)
  obtain ⟨u,hu⟩ := (unitBij (k := k) hp).surjective ua.unit
  have val : (↑u : ZMod (p ^ k)) ^ 3 = a := congrArg Units.val hu
  refine ⟨(↑u : ZMod (p^k)).val,ZMod.val_lt _,fun w => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,
      ZMod.natCast_zmod_val]
  constructor
  · intro h
    have wu : IsUnit (w : ZMod (p^k)) := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (h ▸ ua)
    have := (unitBij (k := k) hp).injective
        (show wu.unit ^ 3 = u ^ 3 from Units.ext (h.trans val.symm))
    exact congrArg Units.val this
  · intro h; rwa [h]
private lemma paramCount (c N H v : ℕ) (hc : c ≠ 0) (hv : v < N) :
    Nat.card {x : Fin (c * (N*H)) // ∃ z : ℕ, x.val = c*z ∧ z ≡ v [MOD N]} = H := by
  let f (i : Fin H) : {x : Fin (c * (N*H)) // ∃ z : ℕ, x.val = c*z ∧ z ≡ v [MOD N]} :=
    ⟨⟨c*(N*i.val+v),Nat.mul_lt_mul_of_pos_left
        (calc
          N*i.val+v < N*(i.val+1) := by rw [Nat.mul_succ]; omega
      _ ≤ N*H := Nat.mul_le_mul_left _ i.isLt) (by omega)⟩,_,rfl,by simp [Nat.ModEq]⟩
  have inj : Function.Injective f := by
    intro i j h; apply Fin.ext
    have e := congrArg (fun z => z.val.val) h
    change c * (N*i.val+v) = c * (N*j.val+v) at e
    have m := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc) e
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<N) (Nat.add_right_cancel m)
  have sur : Function.Surjective f := by
    rintro ⟨⟨x,hx⟩,z,eq,hz⟩
    have zl : z < N*H := (Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hc)).mp (eq ▸ hx)
    have zm : z%N=v := Eq.trans hz (Nat.mod_eq_of_lt hv)
    refine ⟨⟨z/N,(Nat.div_lt_iff_lt_mul (by omega : 0<N)).mpr (by simpa [mul_comm] using zl)⟩,?_⟩
    apply Subtype.ext; apply Fin.ext
    change c * (N*(z/N)+v) = x
    rw [← zm, Nat.div_add_mod]; exact eq.symm
  simpa using (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm
private abbrev fiber (p k a : ℕ) := {x : Fin (p^k) // x.val^3 ≡ a [MOD p^k]}
private lemma rangeOrder {p k a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hlt : a < p ^ k) :
    a.factorization p < k := by
  by_contra! h; exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha) hlt)
    ((hp.pow_dvd_iff_le_factorization ha).mpr h)
private lemma equalOrder {p k b a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hlt : a < p ^ k)
    (h : b ≡ a [MOD p ^ k]) : b ≠ 0 ∧ b.factorization p = a.factorization p := by
  have small := rangeOrder hp ha hlt
  have top : ¬p^k ∣ a := Nat.not_dvd_of_pos_of_lt (by omega) hlt
  have bn : b ≠ 0 := fun hb => top ((h.dvd_iff dvd_rfl).mp (hb ▸ dvd_zero _))
  refine ⟨bn,le_antisymm ?_ ?_⟩
  · by_contra! more
    exact (show ¬a.factorization p+1 ≤ a.factorization p by omega)
      ((hp.pow_dvd_iff_le_factorization ha).mp ((h.dvd_iff (pow_dvd_pow p small)).mp
      ((hp.pow_dvd_iff_le_factorization bn).mpr more)))
  · exact (hp.pow_dvd_iff_le_factorization bn).mp ((h.dvd_iff (pow_dvd_pow p small.le)).mpr
      ((hp.pow_dvd_iff_le_factorization ha).mpr le_rfl))
private lemma nonzeroCount {p k a : ℕ} (hp : p = 2 ∨ p = 5) (ha : a ≠ 0) (hlt : a < p ^ k) :
    Nat.card (fiber p k a) = if 3 ∣ a.factorization p then p^(2*(a.factorization p/3)) else 0 := by
  have pr := prime25 hp
  have ord {x : ℕ} (eq : x^3 ≡ a [MOD p^k]) : 3*x.factorization p = a.factorization p := by
    have h := (equalOrder pr ha hlt eq).2
    simpa [Nat.factorization_pow] using h
  split_ifs with d
  · obtain ⟨s,es⟩ := d
    let u := ordCompl[p] a
    have au : p^(3*s)*u = a := es ▸ Nat.ordProj_mul_ordCompl_eq_self a p
    have small := rangeOrder pr ha hlt
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 3*s ≤ k by omega)
    obtain ⟨v,hv,good⟩ := rootUnit (k := m) hp (Nat.not_dvd_ordCompl pr ha)
    have size : p^k = p^s * (p^m * p^(2*s)) := by rw [← pow_add,← pow_add]; congr 1; omega
    have iff (x : ℕ) : x^3 ≡ a [MOD p^k] ↔ ∃ z : ℕ, x=p^s*z ∧ z ≡ v [MOD p^m] := by
      constructor
      · intro h; have so := ord h
        have eq : x.factorization p = s := by omega
        have ex : x = p^s * ordCompl[p] x := by
          rw [← eq]
          exact (Nat.ordProj_mul_ordCompl_eq_self x p).symm
        refine ⟨_,ex,(good _).mp ?_⟩
        apply Nat.ModEq.mul_left_cancel' (pow_ne_zero (3*s) pr.ne_zero)
        rw [← pow_add, ← hm, au, show p^(3*s) = (p^s)^3 by rw [← pow_mul, mul_comm s],
            ← mul_pow, ← ex]
        exact h
      · rintro ⟨z,rfl,hz⟩; have h := ((good z).mpr hz).mul_left' (p^(3*s))
        rwa [← pow_add,← hm,au,
            show p^(3*s) = (p^s)^3 by rw [← pow_mul, mul_comm s], ← mul_pow] at h
    have e := Equiv.subtypeEquivRight (fun x : Fin (p^k) => iff x.val)
    change Nat.card {x : Fin (p^k) // x.val^3 ≡ a [MOD p^k]} = _
    rw [Nat.card_congr e, size, paramCount _ _ _ _ (pow_ne_zero _ pr.ne_zero) hv, es]
    congr 2; omega
  · have emp : IsEmpty (fiber p k a) := ⟨fun x => d ⟨_,(ord x.2).symm⟩⟩
    simp
private lemma zeroCount {p k : ℕ} (hp : p.Prime) :
    Nat.card (fiber p k 0) = p^(k-(k+2)/3) := by
  let s := (k+2)/3
  have le : s ≤ k := by dsimp [s]; omega
  have size : p^k = p^s * (1 * p^(k-s)) := by rw [one_mul,← pow_add, Nat.add_sub_of_le le]
  have iff (x : ℕ) : x^3 ≡ 0 [MOD p^k] ↔ ∃ z : ℕ, x=p^s*z ∧ z ≡ 0 [MOD 1] := by
    rw [Nat.modEq_zero_iff_dvd]
    have h : p^k ∣ x^3 ↔ p^s ∣ x := by
      rcases eq_or_ne x 0 with rfl|ne
      · simp
      rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _ ne), hp.pow_dvd_iff_le_factorization ne,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]; dsimp [s]; omega
    exact h.trans ⟨fun ⟨z,e⟩ => ⟨z,e,Nat.modEq_one⟩,fun ⟨z,e,_⟩ => ⟨z,e⟩⟩
  have e := Equiv.subtypeEquivRight (fun x : Fin (p^k) => iff x.val)
  change Nat.card {x : Fin (p^k) // x.val^3 ≡ 0 [MOD p^k]} = _
  rw [Nat.card_congr e,size,paramCount _ _ _ _ (pow_ne_zero _ hp.ne_zero) (by decide)]
private noncomputable def localCount (p k a : ℕ) :=
  if a = 0 then p^(k-(k+2)/3) else if 3 ∣ a.factorization p then p^(2*(a.factorization p/3)) else 0
private lemma localFib {p k : ℕ} (hp : p = 2 ∨ p = 5) (a : ZMod (p ^ k)) :
    Nat.card {x : ZMod (p^k) // x^3 = a} = localCount p k a.val := by
  have pr := prime25 hp
  have nz : NeZero (p^k) := ⟨pow_ne_zero _ pr.ne_zero⟩
  let e : Fin (p^k) ≃ ZMod (p^k) :=
    ⟨fun x => (x.val : _),fun x => ⟨x.val,ZMod.val_lt _⟩,
        fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt),
      fun x => ZMod.natCast_zmod_val x⟩
  have eq : Nat.card {x : ZMod (p^k) // x^3=a} = Nat.card (fiber p k a.val) := by
    apply Nat.card_congr; symm
    apply Equiv.subtypeEquiv e; intro x
    have co : e x = (x.val : ZMod (p^k)) := rfl
    rw [co, ← Nat.cast_pow, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  rw [eq]; by_cases ha : a.val=0
  · rw [ha,zeroCount pr]; simp [localCount]
  · simpa [localCount,ha] using nonzeroCount hp ha (ZMod.val_lt _)
private noncomputable def decCRT (k : ℕ) : ZMod (10^k) ≃+* ZMod (2^k) × ZMod (5^k) :=
  (ZMod.ringEquivCongr (by rw [show 10 = 2*5 by decide,mul_pow])).trans
    (ZMod.chineseRemainder (((by decide : Nat.Coprime 2 5).pow_left k).pow_right k))
private lemma decimalCount (k : ℕ) (a : ZMod (10 ^ k)) :
    Nat.card {x : ZMod (10^k) // x^3=a} = localCount 2 k ((a.val : ZMod (2^k))).val *
      localCount 5 k ((a.val : ZMod (5^k))).val := by
  let e := decCRT k
  have pair : e a = ((a.val : ZMod (2^k)),(a.val : ZMod (5^k))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast]
    rfl
  let f := Equiv.subtypeEquiv e.toEquiv (p := fun x => x^3=a) (q := fun y => y^3=e a)
    (fun x => by change x^3 = a ↔ (e x)^3=e a; rw [← map_pow, e.injective.eq_iff])
  let g : {y : ZMod (2^k) × ZMod (5^k) // y^3 = e a} ≃
      {u : ZMod (2^k) // u^3 = (e a).1} × {v : ZMod (5^k) // v^3 = (e a).2} :=
    { toFun := fun y => (⟨y.val.1,congrArg Prod.fst y.2⟩,⟨y.val.2,congrArg Prod.snd y.2⟩)
      invFun := fun y => ⟨(y.1.val,y.2.val),Prod.ext y.1.2 y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (f.trans g),Nat.card_prod,localFib (Or.inl rfl),localFib (Or.inr rfl),pair]
private noncomputable def unitRed {p : ℕ} [Fact p.Prime] (n : ℕ) (u : ℤ_[p]ˣ) :=
  Units.map (PadicInt.toZModPow (p := p) n).toMonoidHom u
private lemma padicUnit {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 5) (u : ℤ_[p]ˣ) :
    ∃! w : ℤ_[p], w^3 = u := by
  choose f hf using fun n : ℕ => (unitBij (k := n) hp).surjective (unitRed n u)
  change ∀ n, f n ^ 3 = unitRed n u at hf
  let v (n : ℕ) := (((f n : (ZMod (p^n))ˣ) : ZMod (p^n)).val : ℤ)
  have compat (n : ℕ) : (p : ℤ)^n ∣ v (n+1)-v n := by
    let ρ := ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p^n))
    have mapped : Units.map ρ.toMonoidHom (f (n+1)) = f n := by
      apply (unitBij hp).injective
      change (Units.map ρ.toMonoidHom (f (n+1)))^3 = (f n)^3
      rw [← map_pow, hf, hf]; ext
      exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (n+1) (Nat.le_succ n)) u.val
    change (p:ℤ)^n ∣ (↑(↑(f (n+1)) : ZMod (p^(n+1))).val : ℤ) - ↑(↑(f n) : ZMod (p^n)).val
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    have h := congrArg Units.val mapped
    change ρ (↑(f (n+1)) : ZMod (p^(n+1))) = _ at h
    rw [← ZMod.natCast_zmod_val (↑(f (n+1)) : ZMod (p^(n+1)))] at h
    rw [map_natCast] at h; simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using h
  let z := PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub v p compat)
  have res (n : ℕ) : PadicInt.toZModPow n z = (f n : ZMod (p^n)) := by
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub v p compat]; simp [v]
  have cube : z^3 = u := by
    apply PadicInt.ext_of_toZModPow.mp; intro n; rw [map_pow,res]; exact congrArg Units.val (hf n)
  refine ⟨z,cube,fun w hw => ?_⟩
  have wu : IsUnit w := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (hw ▸ u.isUnit)
  apply PadicInt.ext_of_toZModPow.mp; intro n; rw [res]
  apply congrArg Units.val (α := (ZMod (p^n))ˣ) (a₂ := f n) (a₁ := unitRed n wu.unit)
  apply (unitBij hp).injective; change unitRed n wu.unit ^ 3 = f n ^ 3; rw [hf]; ext
  change (PadicInt.toZModPow n w)^3 = PadicInt.toZModPow n (u : ℤ_[p])
  rw [← map_pow]; exact congrArg _ hw
private lemma padicCube {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 5) (a : ℤ_[p]) :
    (∃! x : ℤ_[p], x^3 = a) ↔ a=0 ∨ 3 ∣ a.valuation := by
  constructor
  · rintro ⟨x,rfl,_⟩; exact Or.inr ⟨_, PadicInt.valuation_pow ..⟩
  · rintro (rfl|d)
    · exact ⟨0,by simp,fun y hy => (pow_eq_zero_iff (by decide : 3≠0)).mp hy⟩
    by_cases ha : a=0
    · subst a; exact ⟨0,by simp,fun y hy => (pow_eq_zero_iff (by decide : 3≠0)).mp hy⟩
    obtain ⟨s,hs⟩ := d
    obtain ⟨v,hv,unique⟩ := padicUnit hp (PadicInt.unitCoeff ha)
    refine ⟨v*(p:ℤ_[p])^s,?_,?_⟩
    · change (v*(p:ℤ_[p])^s)^3 = a
      rw [mul_pow,hv,← pow_mul,mul_comm s,← hs]; exact (PadicInt.unitCoeff_spec ha).symm
    · intro y hy; have yn : y≠0 := fun h => ha (by simpa [h] using hy.symm)
      have eq : y.valuation=s := by
        have h := congrArg PadicInt.valuation hy
        rw [PadicInt.valuation_pow,hs] at h
        omega
      have cube : (PadicInt.unitCoeff yn : ℤ_[p])^3 = PadicInt.unitCoeff ha := by
        apply mul_right_cancel₀ (pow_ne_zero (3*s)
            (show (p:ℤ_[p])≠0 by exact_mod_cast (Fact.out : p.Prime).ne_zero))
        conv_rhs => rw [← hs,← PadicInt.unitCoeff_spec ha]
        rw [mul_comm 3 s, pow_mul,← mul_pow,← eq,← PadicInt.unitCoeff_spec yn,hy]
      calc y = _ := PadicInt.unitCoeff_spec yn
           _ = _ := by rw [unique _ cube, eq]
private lemma limCube (a : decimalAdicIntegers) :
    (∃! x : decimalAdicIntegers, x^3=a) ↔
    ((decimalAdicEquiv a).1=0 ∨ 3 ∣ (decimalAdicEquiv a).1.valuation) ∧
    ((decimalAdicEquiv a).2=0 ∨ 3 ∣ (decimalAdicEquiv a).2.valuation) := by
  let e := decimalAdicEquiv
  constructor
  · rintro ⟨x,hx,_⟩; have eq : (e x)^3=e a := (map_pow e x 3).symm.trans (congrArg e hx)
    exact ⟨Or.inr ⟨_,(congrArg PadicInt.valuation (congrArg Prod.fst eq)).symm.trans
      (PadicInt.valuation_pow (e x).1 3)⟩, Or.inr ⟨_,
      (congrArg PadicInt.valuation (congrArg Prod.snd eq)).symm.trans
        (PadicInt.valuation_pow (e x).2 3)⟩⟩
  · rintro ⟨h2,h5⟩; obtain ⟨b,hb,ub⟩ := (padicCube (Or.inl rfl) _).mpr h2
    obtain ⟨c,hc,uc⟩ := (padicCube (Or.inr rfl) _).mpr h5
    refine ⟨e.symm (b,c),?_,fun y hy => ?_⟩
    · apply e.injective; rw [map_pow,e.apply_symm_apply]; exact Prod.ext hb hc
    · apply e.injective; rw [e.apply_symm_apply]
      have h : (e y)^3=e a := (map_pow e y 3).symm.trans (congrArg e hy)
      exact Prod.ext (ub _ (congrArg Prod.fst h)) (uc _ (congrArg Prod.snd h))
private lemma sampleUnique (k : ℕ) (hk : 0 < k) (x b : ZMod (10 ^ k))
    (hx : x ^ 3 = 3) (hb : b ^ 3 = 3) : x = b := by
  have card := decimalCount k (3 : ZMod (10^k))
  have h10 : 3 < 10^k := lt_of_lt_of_le (by decide : 3 < 10^1) (Nat.pow_le_pow_right (by decide) hk)
  rw [ZMod.val_ofNat, Nat.mod_eq_of_lt h10] at card
  have l (p : ℕ) (hp : p=2 ∨ p=5) : localCount p k (3 : ZMod (p^k)).val = 1 := by
    have pr := prime25 hp
    have ne : ¬p ∣ (3 : ZMod (p^k)).val := by
      rw [ZMod.val_ofNat]
      have d := (Nat.mod_modEq 3 (p^k)).dvd_iff (dvd_pow_self p hk.ne')
      exact fun h => (hp.elim (· ▸ by decide) (· ▸ by decide) : ¬p∣3) (d.mp h)
    have nz : (3 : ZMod (p^k)).val ≠ 0 := fun h => ne (h ▸ dvd_zero _)
    simp [localCount,nz,Nat.factorization_eq_zero_of_not_dvd ne]
  norm_num only [Nat.cast_ofNat] at card
  rw [l 2 (Or.inl rfl),l 5 (Or.inr rfl),one_mul] at card
  obtain ⟨z,all⟩ := Nat.card_eq_one_iff_exists.mp card
  exact congrArg Subtype.val ((all ⟨x,hx⟩).trans (all ⟨b,hb⟩).symm)
private lemma digits : ∃ c d : decimalAdicIntegers, c^3=3 ∧ 3*d=1 ∧
    c.val 3=587 ∧ c.val 12=87895134587 ∧ d.val 3=667 ∧ (-7 : decimalAdicIntegers).val 3=993 := by
  have u (p : ℕ) [Fact p.Prime] (hp : p=2 ∨ p=5) : IsUnit (3 : ℤ_[p]) := by
    apply PadicInt.isUnit_iff.mpr
    exact (PadicInt.norm_natCast_eq_one_iff (n := 3)).mpr (hp.elim (· ▸ by decide) (· ▸ by decide))
  have h2 := u 2 (Or.inl rfl); have h5 := u 5 (Or.inr rfl)
  obtain ⟨b,hb,_⟩ := padicUnit (Or.inl rfl) h2.unit
  obtain ⟨c,hc,_⟩ := padicUnit (Or.inr rfl) h5.unit
  let e := decimalAdicEquiv
  let x := e.symm (b,c); let d := e.symm ((↑h2.unit⁻¹ : ℤ_[2]),(↑h5.unit⁻¹ : ℤ_[5]))
  have hx : x^3=3 := by
    apply e.injective
    rw [map_pow,e.apply_symm_apply,map_ofNat]
    exact Prod.ext hb hc
  have hd : 3*d=1 := by
    apply e.injective; rw [map_mul,map_ofNat,e.apply_symm_apply,map_one]
    exact Prod.ext h2.unit.mul_inv h5.unit.mul_inv
  let ev (n : ℕ) := (Pi.evalRingHom _ n).comp decimalAdicIntegers.subtype
  have red (n : ℕ) : (x.val n)^3=3 :=
      (map_pow (ev n) x 3).symm.trans ((congrArg (ev n) hx).trans (map_ofNat ..))
  have dt : (3 : ZMod (10^3))*d.val 3=1 := by
    have h := congrArg (ev 3) hd
    rw [map_mul,map_ofNat,map_one] at h; exact h
  refine ⟨x,d,hx,hd,sampleUnique 3 (by decide) _ _ (red _) (by decide +kernel),
    sampleUnique 12 (by decide) _ _ (red _) (by decide +kernel),?_,?_⟩
  · calc d.val 3 = 667*(3*d.val 3) := by
           have coef : (667:ZMod (10^3))*3=1 := by decide
           rw [← mul_assoc,coef,one_mul]
         _ = _ := by rw [dt,mul_one]
  · decide +kernel
/-- **Cube fibers at every decimal precision.**
For a target modulo a power of ten, count its cube roots by multiplying the local counts at two
and five. At precision $k$ the zero component contributes $p^{k-\lceil k/3\rceil}$; a nonzero
component of valuation $r$ contributes zero unless $3$ divides $r$, and then contributes
$p^{2r/3}$. In the decimal-adic ring a target has a unique cube root precisely when each nonzero
component has valuation divisible by three; otherwise it has no root. The first three digits of
minus seven, one third and the cube root of three give the residues 993, 667 and 587. The latter
root has residue 087895134587 at twelve digits.
Source: posed as an exercise in Andrew Sutherland, MIT 18.785 Number Theory I, Fall 2021,
Problem Set 4, Problem 3(b),(d),(g),(h), p. 3,
<https://math.mit.edu/classes/18.785/2021fa/ProblemSet4.pdf#page=3>. The general fiber counts,
inverse-limit criterion and twelve-digit lift are derived here. -/
public theorem decimal_adic_cube_fibers_at_every_precision :
    letI _decimalCubeAtFive : Fact (Nat.Prime 5) := ⟨by decide⟩
    (∀ (k : ℕ) (a : ZMod (10^k)), let size (p : ℕ) := let b := (a.val : ZMod (p^k)).val
        if b=0 then p^(k-(k+2)/3)
            else if 3 ∣ b.factorization p then p^(2*(b.factorization p/3)) else 0
      Nat.card {x : ZMod (10^k) // x^3=a} = size 2 * size 5) ∧
    (∀ a : decimalAdicIntegers, (∃! x : decimalAdicIntegers, x^3=a) ↔
      ((decimalAdicEquiv a).1=0 ∨ 3 ∣ (decimalAdicEquiv a).1.valuation) ∧
      ((decimalAdicEquiv a).2=0 ∨ 3 ∣ (decimalAdicEquiv a).2.valuation)) ∧
    (∀ x y : decimalAdicIntegers, x^3=y^3 → x=y) ∧
    ∃ c d : decimalAdicIntegers, c^3=3 ∧ 3*d=1 ∧ c.val 3=587 ∧ c.val 12=87895134587 ∧
      d.val 3=667 ∧ (-7 : decimalAdicIntegers).val 3=993 := by
  refine ⟨decimalCount,limCube,?_,digits⟩
  intro x y h
  have eq : (decimalAdicEquiv x)^3=decimalAdicEquiv (x^3) := (map_pow ..).symm
  have c := (limCube (x^3)).mpr
    ⟨Or.inr ⟨_,(congrArg PadicInt.valuation (congrArg Prod.fst eq)).symm.trans
    (PadicInt.valuation_pow _ _)⟩,
    Or.inr ⟨_,(congrArg PadicInt.valuation (congrArg Prod.snd eq)).symm.trans
      (PadicInt.valuation_pow _ _)⟩⟩
  exact c.unique rfl h.symm
end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Ideal NumberField
variable {R : Type*} [CommRing R]

private def generators (I : Ideal R) (a : R) :=
  {z : R ⧸ span {a} // span {z} = I.map (Ideal.Quotient.mk (span {a}))}
private abbrev divisor (I : Ideal R) (a : R) := (span {a} : Ideal R).colon (I : Set R)
private lemma param [IsDedekindDomain R] (I : Ideal R) {a : R}
    (hi : a ∈ I) (ha : a ≠ 0) : ∃ E : (R ⧸ divisor I a)ˣ ≃ generators I a,
      ∀ (u v : (R ⧸ divisor I a)ˣ) (r : R), Ideal.Quotient.mk _ r = (u : R ⧸ divisor I a) →
        (E (u * v)).1 = Ideal.Quotient.mk _ r * (E v).1 := by
  classical
  obtain ⟨b,hb⟩ := IsDedekindDomain.exists_eq_span_pair hi ha
  let A : Ideal R := span {a}; let q := Ideal.Quotient.mk A; let J := divisor I a
  have za : q a=0 := Quotient.eq_zero_iff_mem.mpr (subset_span (by simp))
  have im : I.map q=span {q b} := by rw [hb,map_span]; simp [za]
  have mem (r : R) : r∈J ↔ q r*q b=0 := by
    rw [← map_mul,Quotient.eq_zero_iff_mem]; constructor
    · intro h; exact Submodule.mem_colon.mp h _ (hb ▸ subset_span (by simp))
    · intro h; apply Submodule.mem_colon.mpr; intro x hx
      change x∈I at hx; rw [hb,Ideal.mem_span_pair] at hx; obtain ⟨u,v,rfl⟩ := hx
      change r*(_+_)∈A
      convert A.add_mem (A.mul_mem_left (r*u) (show a∈A from subset_span (by simp)))
        (A.mul_mem_left v h) using 1; ring
  let rep (x : R ⧸ J) :=
    (Ideal.Quotient.mk_surjective x).choose
  have hr (x : R ⧸ J) : Ideal.Quotient.mk _ (rep x)=x :=
    (Ideal.Quotient.mk_surjective x).choose_spec
  let F (x : R ⧸ J) := q (rep x)*q b
  have eq (r s : R) : q r*q b=q s*q b ↔ Ideal.Quotient.mk J r=Ideal.Quotient.mk J s := by
    rw [← sub_eq_zero,← sub_mul,← map_sub,← mem,Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  have val (r : R) : F (Ideal.Quotient.mk J r)=q r*q b := (eq _ _).mpr (hr _)
  have inj : Function.Injective F := fun x y h ↦ (hr x).symm.trans (((eq _ _).mp h).trans (hr y))
  have mult (r : R) (x : R ⧸ J) : F (Ideal.Quotient.mk J r*x)=q r*F x := by
    rw [← hr x,← map_mul,val,val,map_mul,mul_assoc]
  have one : F 1 = q b := by rw [← map_one (Ideal.Quotient.mk J),val,map_one,one_mul]
  have gen (x : R ⧸ J) : span {F x}=I.map q ↔ IsUnit x := by
    rw [im]; constructor
    · intro h; have memb : q b∈span {F x} := h ▸ subset_span (by simp)
      obtain ⟨c,hc⟩ := mem_span_singleton.mp memb; obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective c
      exact isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk J r,
        inj (by rw [mul_comm,mult,one,hc,mul_comm])⟩
    · rintro ⟨u,rfl⟩; apply le_antisymm
      · apply (span_singleton_le_iff_mem _).mpr; exact mem_span_singleton.mpr ⟨_,mul_comm ..⟩
      · apply (span_singleton_le_iff_mem _).mpr; apply mem_span_singleton.mpr
        refine ⟨q (rep (↑u⁻¹)),?_⟩; rw [mul_comm,← mult,hr,Units.inv_mul]; exact one.symm
  let G (u : (R ⧸ J)ˣ) : generators I a := ⟨F u,(gen _).mpr u.isUnit⟩
  have bij : Function.Bijective G := by
    constructor
    · intro u v h; exact Units.ext (inj (congrArg Subtype.val h))
    · rintro ⟨z,hz⟩; have memz : z∈span {q b} := by rw [← im,← hz]; exact subset_span (by simp)
      obtain ⟨c,hc⟩ := mem_span_singleton.mp memz; obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective c
      have ez : F (Ideal.Quotient.mk J r)=z := by rw [val,hc,mul_comm]
      obtain ⟨u,hu⟩ := (gen _).mp (ez ▸ hz); exact ⟨u,Subtype.ext ((congrArg F hu).trans ez)⟩
  refine ⟨Equiv.ofBijective G bij,?_⟩; intro u v r hr'; change F ((u: R ⧸ J)*v)=q r*F v
  rw [← hr',mult]

private def unitsAs {S : Type*} [CommRing S] : Sˣ ≃ {s : S // IsUnit s} where
  toFun a := ⟨_,a.isUnit⟩
  invFun a := a.2.unit
  left_inv a := Units.ext a.isUnit.unit_spec
  right_inv a := Subtype.ext a.2.unit_spec
private lemma countPower {K : Type*} [Field K] [NumberField K] {P : Ideal (𝓞 K)}
    [P.IsMaximal] (hp : P ≠ ⊥) (i : ℕ) :
    Nat.card ((𝓞 K ⧸ P ^ (i + 1))ˣ) = P.absNorm ^ i * (P.absNorm - 1) := by
  classical
  let f := Quotient.factor (Ideal.pow_le_self (I := P) (Nat.succ_ne_zero i))
  have sur : Function.Surjective f := Quotient.factor_surjective _
  have crit (x : 𝓞 K ⧸ P^(i+1)) : IsUnit x ↔ f x ≠ 0 := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.isUnit_mk_pow_iff_notMem P (Nat.succ_ne_zero i)]
    exact Quotient.eq_zero_iff_mem.not.symm
  have ppos : P.absNorm≠0 := (absNorm_eq_zero_iff.not).mpr hp
  have cardP (n : ℕ) : Nat.card (𝓞 K ⧸ P^n)=P.absNorm^n := by
    rw [← Submodule.cardQuot_apply,← absNorm_apply,map_pow]
  have base : Nat.card (𝓞 K ⧸ P)=P.absNorm := by simpa using cardP 1
  have ck := AddSubgroup.card_ker_mul_card_of_surjective (f := f.toAddMonoidHom) sur
  rw [cardP,base,pow_succ P.absNorm i] at ck
  have ker : Nat.card f.toAddMonoidHom.ker=P.absNorm^i :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ppos) ck
  let finiteSecondGenPow : Finite (𝓞 K ⧸ P^(i+1)) :=
    Nat.finite_of_card_ne_zero ((cardP _) ▸ pow_ne_zero _ ppos)
  let fintypeSecondGenPow := Fintype.ofFinite (𝓞 K ⧸ P^(i+1))
  rw [Nat.card_congr unitsAs,Nat.card_congr (Equiv.subtypeEquivRight crit)]
  change Nat.card {x : 𝓞 K ⧸ P^(i+1) // ¬x∈f.toAddMonoidHom.ker} = _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card,ker,cardP,pow_succ,Nat.mul_sub_left_distrib,mul_one]

private lemma countFactors {K : Type*} [Field K] [NumberField K] (U : Finset (Ideal (𝓞 K)))
    (e : Ideal (𝓞 K) → ℕ) (h : ∀ P ∈ U, P.IsMaximal ∧ P ≠ ⊥ ∧ 0 < e P) :
    Nat.card ((𝓞 K ⧸ ∏ P ∈ U, P ^ e P)ˣ)=∏ P ∈ U,P.absNorm ^ (e P - 1) * (P.absNorm - 1) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    have eq : (∏ P ∈ (∅ : Finset (Ideal (𝓞 K))), P^e P) = ⊤ := by simp [Ideal.one_eq_top]
    exact (congrArg (fun J : Ideal (𝓞 K) ↦ Nat.card (𝓞 K ⧸ J)ˣ) eq).trans
      (by rw [Finset.prod_empty]; exact Nat.card_unique)
  | @insert P U hn ih =>
    have m := h P (by simp); let primeSecondGen := m.1
    have hU (Q) (hQ : Q∈U) := h Q (Finset.mem_insert_of_mem hQ)
    have cp : IsCoprime (P^e P) (∏ Q∈U,Q^e Q) := by
      apply IsCoprime.prod_right; intro Q hQ
      let primeOtherSecondGen := (hU Q hQ).1
      exact (Ideal.isCoprime_of_isMaximal (I := P) (J := Q) (fun eq ↦ hn (eq ▸ hQ))).pow
    rw [Finset.prod_insert hn,Finset.prod_insert hn]
    let E := Ideal.quotientMulEquivQuotientProd _ _ cp
    have eq := Nat.card_congr ((Units.mapEquiv E.toMulEquiv).trans (MulEquiv.prodUnits)).toEquiv
    rw [eq,Nat.card_prod,ih hU]
    obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero m.2.2.ne'; rw [en,countPower m.2.1]; simp

/-- **Counting the second generators that complete a prescribed element of a number-ring ideal.**
Let $I$ be an ideal of the ring of integers $\mathcal O$ of a number field, $a\in I$ nonzero, and
$J=(a\mathcal O:I)$. Modulo $a\mathcal O$, the $b$ with $I=(a,b)$ form a set on which
$(\mathcal O/J)^\times$ acts simply transitively. If $J=\prod\mathfrak p^{e_{\mathfrak p}}$ over
finitely many distinct nonzero maximal ideals with positive exponents, there are
$\prod N\mathfrak p^{e_{\mathfrak p}-1}(N\mathfrak p-1)$ of them, where $N$ is the absolute norm.

Source: A. V. Sutherland, MIT 18.785, Fall 2016, Lecture 3, Theorem 3.33, p. 8,
<https://math.mit.edu/classes/18.785/2016fa/LectureNotes3.pdf#page=8>. The existence of two
generators is taken as known. The parametrization and count are derived here. -/
public theorem dedekind_second_generator_residue_count (K : Type*) [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) {a : 𝓞 K} (hi : a ∈ I) (ha : a ≠ 0) :
    let A := Ideal.span {a}; let J := A.colon (I : Set (𝓞 K))
    let B := {z : 𝓞 K ⧸ A // Ideal.span {z}=I.map (Ideal.Quotient.mk A)}
    (∃ E : (𝓞 K ⧸ J)ˣ ≃ B, ∀ (u v : (𝓞 K ⧸ J)ˣ) (r : 𝓞 K), Ideal.Quotient.mk J r=(u : 𝓞 K ⧸ J) →
      (E (u*v)).1=Ideal.Quotient.mk A r*(E v).1) ∧
    ∀ (U : Finset (Ideal (𝓞 K))) (e : Ideal (𝓞 K) → ℕ),
      (∀ P ∈ U, P.IsMaximal ∧ P ≠ ⊥ ∧ 0<e P) → J=∏ P ∈ U,P^e P →
        Nat.card B=∏ P ∈ U,P.absNorm^(e P-1)*(P.absNorm-1) := by
  dsimp only
  obtain ⟨E,H⟩ := param I hi ha
  exact ⟨⟨E,H⟩,fun U e h eq ↦ (Nat.card_congr E.symm).trans (by
    change Nat.card (𝓞 K ⧸ (Ideal.span {a} : Ideal (𝓞 K)).colon (I : Set (𝓞 K)))ˣ = _
    rw [eq]; exact countFactors U e h)⟩

end
end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Tactic.LinearCombination
public import MathlibExt.NumberTheory.QuadraticTower.Action

/-!
# Norms from unramified quadratic extensions

Internal module for `MathlibExt.NumberTheory.NumberField.MartinetTotallyRealTowers`.
`global_norm` gives, for a Galois extension `E / K` of totally real number fields unramified at
every finite prime, a norm criterion for each quadratic step `B / A` between fixed fields,
assuming `FirstAll`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MartinetTotallyRealTowers.Internal.SUnits

noncomputable section

open NumberField IsDedekindDomain Finset
open scoped NumberField
open NumberField.QuadraticTower.Internal (PrimeAt ord ord_mul ord_translate translate act)
variable {K : Type} [Field K] [NumberField K]

/-- Corollary of `HeightOneSpectrum.valuationOfNeZero_eq`: `ord` via `valuationOfNeZero`. -/
theorem ord_eq_valuationOfNeZero (P : PrimeAt K) (x : Kˣ) :
    ord P x = -(P.valuationOfNeZero x).toAdd :=
  congrArg (fun t => -WithZero.log t) (P.valuationOfNeZero_eq x).symm

private def Supported (S : Finset (PrimeAt K)) (x : Kˣ) := ∀ P ∉ S, ord P x = 0
private def FreeSet {I : Type} (s : I → Kˣ) :=
  ∀ i j, ∀ z : Kˣ, s i = s j * z ^ 2 → i = j

private theorem mul (P : PrimeAt K) (a b : Kˣ) : ord P (a * b) = ord P a + ord P b :=
  ord_mul P a b

private theorem power (P : PrimeAt K) :
    ∃ x : Kˣ, Supported {P} x ∧ 0 < ord P x := by
  let A : (nonZeroDivisors (Ideal (𝓞 K))) := ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩
  let m := Nat.card (ClassGroup (𝓞 K))
  have hm : 0 < m := Nat.card_pos
  have he : ClassGroup.mk0 (A ^ m) = 1 := by rw [map_pow]; exact pow_card_eq_one'
  have hp : Submodule.IsPrincipal (P.asIdeal ^ m : Ideal (𝓞 K)) :=
    (ClassGroup.mk0_eq_one_iff (A ^ m).prop).mp he
  let a := Submodule.IsPrincipal.generator (P.asIdeal ^ m : Ideal (𝓞 K))
  have hgen : Ideal.span {a} = P.asIdeal ^ m := Submodule.IsPrincipal.span_singleton_generator _
  have ha : a ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_eq_bot.mpr rfl] at hgen
    exact pow_ne_zero m P.ne_bot hgen.symm
  let x := Units.mk0 (a : K) (by exact fun h => ha (Subtype.ext h))
  have hv (Q : PrimeAt K) : WithZero.exp (-ord Q x) = Q.intValuation a := by
    rw [ord_eq_valuationOfNeZero, neg_neg, ← HeightOneSpectrum.valuation_of_algebraMap (K := K)]
    exact Q.valuationOfNeZero_eq x
  refine ⟨x, ?_, ?_⟩
  · intro Q hQ
    have hn : a ∉ Q.asIdeal := by
      intro h
      have hle : P.asIdeal ^ m ≤ Q.asIdeal := hgen ▸ (Ideal.span_singleton_le_iff_mem _).mpr h
      have he : P.asIdeal ≤ Q.asIdeal := fun r hr => Q.isPrime.mem_of_pow_mem m
        (hle (Ideal.pow_mem_pow hr _))
      have eq := P.isMaximal.eq_of_le Q.isPrime.ne_top he
      exact hQ (mem_singleton.mpr (HeightOneSpectrum.ext eq.symm))
    have e := hv Q
    rw [(Q.intValuation_eq_one_iff_mem_primeCompl _).mpr hn, ← WithZero.exp_zero,
      WithZero.exp_injective.eq_iff, neg_eq_zero] at e
    exact e
  · have hl : a ∈ P.asIdeal := (Ideal.span_singleton_le_iff_mem _).mp
      (hgen.trans_le (Ideal.pow_le_self hm.ne'))
    have h := (P.intValuation_lt_one_iff_mem a).mpr hl
    rw [← hv, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    omega

private def embed : (𝓞 K)ˣ →* Kˣ := _root_.Units.map (algebraMap (𝓞 K) K).toMonoidHom

private theorem reflect {a b : (𝓞 K)ˣ} (z : Kˣ) (h : embed a = embed b * z ^ 2) :
    ∃ y : (𝓞 K)ˣ, a = b * y ^ 2 := by
  have : Fact (0 < (2 : ℕ)) := ⟨by decide⟩
  have he : a / b ∈ (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range := by
    rw [← selmerGroup.fromUnit_ker (K := K)]
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨z, ?_⟩
    change z ^ 2 = embed (a / b)
    rw [map_div, h, mul_comm, mul_div_cancel_right]
  obtain ⟨y, hy⟩ := he
  change y ^ 2 = a / b at hy
  exact ⟨y, by rw [hy, mul_div_cancel]⟩

private theorem basic [IsTotallyReal K] :
    ∃ s : Fin (2 ^ (Units.rank K + 1)) → Kˣ, FreeSet s ∧ ∀ i, Supported ∅ (s i) := by
  classical
  let I := Bool × (Fin (Units.rank K) → Fin 2)
  let eq : Fin (2 ^ (Units.rank K + 1)) ≃ I := (Fintype.equivFinOfCardEq (α := I)
    (by simp [I, Fintype.card_fun, pow_succ'])).symm
  let sign (b : Bool) : (𝓞 K)ˣ := if b then -1 else 1
  let expn (i : I) (j : Fin (Units.rank K)) : ℤ := (i.2 j).val
  let f (i : I) := sign i.1 * ∏ j, Units.fundSystem K j ^ expn i j
  have hsign (b : Bool) : sign b ∈ Units.torsion K := by
    rw [Units.mem_torsion]; intro w
    cases b <;> simp [sign]
    have hh := InfinitePlace.norm_embedding_eq w (-1 : K)
    simpa using hh.symm
  have hd (i : I) := Units.fun_eq_repr K (x := f i) (f := expn i) (hsign i.1) rfl
  refine ⟨fun i => embed (f (eq i)), ?_, fun i P _ => ?_⟩
  · intro i j z hz
    obtain ⟨y, hy⟩ := reflect z hz
    obtain ⟨⟨ζ, t⟩, hyt, _⟩ := Units.exist_unique_eq_mul_prod K y
    have hrepr : f (eq i) = sign (eq j).1 * ζ.val ^ 2 *
        ∏ k, Units.fundSystem K k ^ (expn (eq j) k + (t k + t k)) := by
      rw [hy, hyt]
      simp only [zpow_add, prod_mul_distrib, sq]
      unfold f; ac_rfl
    have heq := Units.fun_eq_repr K ((Units.torsion K).mul_mem (hsign (eq j).1)
      ((Units.torsion K).pow_mem ζ.prop 2)) hrepr
    have he : (eq i).2 = (eq j).2 := by
      ext k
      have e := congrFun ((hd (eq i)).trans heq.symm) k
      simp only [expn] at e
      omega
    have ep : expn (eq i) = expn (eq j) := by unfold expn; rw [he]
    unfold f at hy
    rw [ep, mul_right_comm (sign (eq j).1), mul_left_inj] at hy
    apply eq.injective
    refine Prod.ext ?_ he
    let w := Classical.arbitrary (InfinitePlace K)
    let ρ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
    have hr := congrArg (fun u : (𝓞 K)ˣ => ρ ((u : 𝓞 K) : K)) hy
    cases ei : (eq i).1 <;> cases ej : (eq j).1 <;> try rfl
    all_goals
      simp [sign, ei, ej, map_pow] at hr
      nlinarith [sq_nonneg (ρ ((y : 𝓞 K) : K))]
  · change ord P (embed (f (eq i))) = 0
    have hv : P.valuationOfNeZero (embed (f (eq i))) = 1 := P.valuation_of_unit_eq (K := K) _
    rw [ord_eq_valuationOfNeZero, hv]; rfl

private theorem many [IsTotallyReal K] (S : Finset (PrimeAt K)) :
    ∃ s : Fin (2 ^ (Units.rank K + 1 + S.card)) → Kˣ, FreeSet s ∧ ∀ i, Supported S (s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (basic (K := K))
  | @insert P S hp ih =>
    obtain ⟨s, hs, hS⟩ := ih
    let Good (n : ℕ) := ∃ x : Kˣ, Supported (insert P S) x ∧ ord P x = n ∧ 0 < n
    have ex : ∃ n, Good n := by
      obtain ⟨x, hx, hh⟩ := power P
      exact ⟨(ord P x).toNat, x, fun Q hq => hx Q (fun h => hq (mem_insert.mpr
        (Or.inl (mem_singleton.mp h)))), by omega, by omega⟩
    obtain ⟨x, hx, hh, hm⟩ := Nat.find_spec ex
    let I := Fin (2 ^ (Units.rank K + 1 + S.card))
    let e : Fin (2 ^ (Units.rank K + 1 + (insert P S).card)) ≃ Bool × I :=
      (Fintype.equivFinOfCardEq (α := Bool × I) (by simp [I, card_insert_of_notMem hp,
        ← add_assoc, pow_succ'])).symm
    let f (i : Bool × I) := s i.2 * (if i.1 then x else 1)
    have hf (i) : Supported (insert P S) (f i) := by
      intro Q hq
      simp only [mem_insert, not_or] at hq
      rw [show f i = _ from rfl, mul, hS i.2 Q hq.2, zero_add]
      split
      · exact hx Q (by simpa using hq)
      · simp [ord_eq_valuationOfNeZero]
    refine ⟨fun i => f (e i), ?_, fun i => hf _⟩
    intro i j z h
    change f (e i) = f (e j) * z ^ 2 at h
    have hz : Supported (insert P S) z := by
      intro Q hq
      have hv := congrArg (ord Q) h
      rw [hf _ Q hq, mul Q _ (z ^ 2), sq, mul Q z z, hf _ Q hq] at hv
      omega
    have hn : ¬ (ord P z ≠ 0 ∧ (ord P z).natAbs < Nat.find ex) := by
      rintro ⟨hne, hlt⟩
      apply Nat.find_min ex hlt
      by_cases hv : 0 < ord P z
      · exact ⟨z, hz, by omega, by omega⟩
      · have inv (Q : PrimeAt K) : ord Q z⁻¹ = -ord Q z := by simp [ord_eq_valuationOfNeZero]
        exact ⟨z⁻¹, fun Q hq => by rw [inv, hz Q hq, neg_zero], by rw [inv]; omega, by omega⟩
    have hb : (e i).1 = (e j).1 := by
      have hv := congrArg (ord P) h
      unfold f at hv
      rw [mul P _ (z ^ 2), mul P (s _) _, mul P (s _) _, sq, mul P z z, hS _ P hp, hS _ P hp] at hv
      have h1 : ord P (1 : Kˣ) = 0 := by simp [ord_eq_valuationOfNeZero]
      cases hi : (e i).1 <;> cases hj : (e j).1 <;> simp [hi, hj, h1] at hv ⊢ <;> omega
    unfold f at h
    rw [hb, mul_right_comm (s (e j).2), mul_left_inj] at h
    exact e.injective (Prod.ext hb (hs _ _ z h))

/-- For totally real `K`: `2 ^ (rank + 1 + |S|)` `S`-units of `K`, distinct modulo squares. -/
theorem exists_sUnit_square_classes [IsTotallyReal K] (S : Finset (PrimeAt K)) :
    ∃ s : Fin (2 ^ (Units.rank K + 1 + S.card)) → Kˣ,
      (∀ i j, ∀ z : K, (s i : K) = s j * z ^ 2 → i = j) ∧
        ∀ i, ∀ P ∉ S, P.valuation K (s i : K) = 1 := by
  obtain ⟨s, hs, hv⟩ := many S
  refine ⟨s, fun i j z h => ?_, fun i P hP => ?_⟩
  · have hn : z ≠ 0 := by intro he; rw [he] at h; exact (s i).ne_zero (by simpa using h)
    exact hs i j (Units.mk0 z hn) (Units.ext h)
  · have e := hv i P hP
    rw [ord_eq_valuationOfNeZero, neg_eq_zero] at e
    rw [← HeightOneSpectrum.valuationOfNeZero_eq]
    exact congrArg (fun v : ℤ => WithZero.exp v) e

private theorem ord_zpow (P : PrimeAt K) (a : Kˣ) (n : ℤ) : ord P (a ^ n) = n * ord P a := by
  simp [ord_eq_valuationOfNeZero, map_zpow, toAdd_zpow]

private theorem ordinary (x : Kˣ) (hx : Supported ∅ x) : ∃ e : (𝓞 K)ˣ, embed e = x := by
  have h (P : PrimeAt K) : P.valuation K (x : K) = 1 := by
    have e := hx P (notMem_empty _)
    rw [ord_eq_valuationOfNeZero, neg_eq_zero] at e
    rw [← HeightOneSpectrum.valuationOfNeZero_eq]
    exact congrArg (fun v : ℤ => WithZero.exp v) e
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (x : K)
    (fun P => (h P).le)
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (x : K)⁻¹
    (fun P => by rw [map_inv₀, h, inv_one])
  have e : a * b = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_mul, map_one, ha, hb, mul_inv_cancel₀ x.ne_zero]
  exact ⟨⟨a, b, e, by rw [mul_comm, e]⟩, Units.ext ha⟩

private theorem sign [IsTotallyReal K] (t : Units.torsion K) :
    t.val = 1 ∨ t.val = -1 := by
  let w := Classical.arbitrary (InfinitePlace K)
  let ρ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  have h : ‖ρ (t.val.val : K)‖ = 1 := (InfinitePlace.norm_embedding_of_isReal
      (IsTotallyReal.isReal w) _).trans
    ((Units.mem_torsion K).mp t.prop w)
  rw [Real.norm_eq_abs, abs_eq (show (0 : ℝ) ≤ 1 by norm_num)] at h
  rcases h with e | e
  · left; apply Units.ext; apply Subtype.ext; apply ρ.injective; exact e.trans (map_one _).symm
  · right; apply Units.ext; apply Subtype.ext; apply ρ.injective
    change _ = ρ (-1); rw [map_neg, map_one]; exact e

private def Covers (S : Finset (PrimeAt K)) {I : Type} (s : I → Kˣ) :=
  ∀ x : Kˣ, Supported S x → ∃ i, ∃ z : Kˣ, x = s i * z ^ 2

private theorem small [IsTotallyReal K] : ∃ s : Fin (2 ^ (Units.rank K + 1)) → Kˣ,
    Covers ∅ s := by
  classical
  let I := Bool × (Fin (Units.rank K) → Fin 2)
  let eq : Fin (2 ^ (Units.rank K + 1)) ≃ I := (Fintype.equivFinOfCardEq (α := I)
    (by simp [I, Fintype.card_fun, pow_succ'])).symm
  let f (i : I) := (if i.1 then (-1 : (𝓞 K)ˣ) else 1) *
    ∏ j, Units.fundSystem K j ^ ((i.2 j).val : ℤ)
  refine ⟨fun i => embed (f (eq i)), ?_⟩
  intro x hx
  obtain ⟨e, rfl⟩ := ordinary _ hx
  obtain ⟨⟨t, g⟩, he, _⟩ := Units.exist_unique_eq_mul_prod K e
  let u (j) : Fin 2 := ⟨(g j % 2).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then (-1 : (𝓞 K)ˣ) else 1) = t.val := by
    rcases sign t with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  refine ⟨eq.symm (b, u), embed (∏ j, Units.fundSystem K j ^ (g j / 2)), ?_⟩
  simp only [eq.apply_symm_apply]
  rw [← map_pow, ← map_mul]
  apply congrArg embed
  rw [he]
  change t.val * ∏ j, Units.fundSystem K j ^ (g j) = _
  unfold f; dsimp only
  rw [hb, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [sq, ← zpow_add, ← zpow_add]
  congr 1; unfold u; dsimp; omega

private theorem few [IsTotallyReal K] (S : Finset (PrimeAt K)) :
    ∃ s : Fin (2 ^ (Units.rank K + 1 + S.card)) → Kˣ, Covers S s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (small (K := K))
  | @insert P S hp ih =>
    obtain ⟨s, hs⟩ := ih
    let Good (n : ℕ) := ∃ x : Kˣ, Supported (insert P S) x ∧ ord P x = n ∧ 0 < n
    have ex : ∃ n, Good n := by
      obtain ⟨x, hx, hh⟩ := power P
      exact ⟨(ord P x).toNat, x, fun Q hq => hx Q (fun h => hq (mem_insert.mpr
        (Or.inl (mem_singleton.mp h)))), by omega, by omega⟩
    obtain ⟨x, hx, hh, hm⟩ := Nat.find_spec ex
    let I := Fin (2 ^ (Units.rank K + 1 + S.card))
    let e : Fin (2 ^ (Units.rank K + 1 + (insert P S).card)) ≃ Fin 2 × I :=
      (Fintype.equivFinOfCardEq (α := Fin 2 × I) (by simp [I, card_insert_of_notMem hp,
        ← add_assoc, pow_succ'])).symm
    refine ⟨fun i => s (e i).2 * x ^ ((e i).1.val : ℤ), ?_⟩
    intro y hy
    let k := ord P y / ord P x
    let z := y * x ^ (-k)
    have hz (Q : PrimeAt K) : ord Q z = ord Q y - k * ord Q x := by
      unfold z; rw [mul, ord_zpow]; ring
    have hs' : Supported S z := by
      intro Q hQ
      by_cases e : Q = P
      · subst Q
        have h0 : 0 < ord P x := by omega
        have h : ord P z = ord P y % ord P x := by
          rw [hz, Int.emod_def, mul_comm k]
        have h1 := Int.emod_nonneg (ord P y) h0.ne'
        have h2 := Int.emod_lt_of_pos (ord P y) h0
        by_contra hn
        apply Nat.find_min ex (show (ord P z).toNat < Nat.find ex by omega)
        refine ⟨z, ?_, by omega, by omega⟩
        intro R hR; rw [hz, hy R hR, hx R hR]; ring
      have h : Q ∉ insert P S := by simp [e, hQ]
      rw [hz, hy Q h, hx Q h]; ring
    obtain ⟨i, w, hw⟩ := hs z hs'
    let b : Fin 2 := ⟨(k%2).toNat, by omega⟩
    refine ⟨e.symm (b, i), w * x ^ (k / 2), ?_⟩
    simp only [e.apply_symm_apply]
    have he : y = z * x ^ k := by unfold z; rw [zpow_neg, inv_mul_cancel_right]
    have ht : x ^ k = x ^ (b.val : ℤ) * (x ^ (k / 2)) ^ 2 := by
      rw [sq, ← zpow_add, ← zpow_add]; congr 1; unfold b; dsimp; omega
    rw [he, hw, ht, mul_pow]; ac_rfl
private theorem Supported.mul' {S : Finset (PrimeAt K)} {x y : Kˣ}
    (hx : Supported S x) (hy : Supported S y) : Supported S (x * y) := by
  intro P hp; rw [mul, hx P hp, hy P hp, add_zero]

private theorem Supported.div' {S : Finset (PrimeAt K)} {x y : Kˣ}
    (hx : Supported S x) (hy : Supported S y) : Supported S (x / y) := by
  have he (P : PrimeAt K) : ord P y⁻¹ = -ord P y := by simp [ord_eq_valuationOfNeZero]
  rw [div_eq_mul_inv]; exact hx.mul' fun P hp => by rw [he, hy P hp, neg_zero]

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal K] [IsTotallyReal E]

private theorem count_norm (S : Finset (PrimeAt K)) (T : Finset (PrimeAt E))
    (i : Kˣ →* Eˣ) (N : Eˣ →* Kˣ) (a d : Kˣ)
    (ha : Supported S a) (hd : Supported S d) (hns : ∀ z : Kˣ, d ≠ z ^ 2)
    (hsq : ∃ t : Eˣ, i d = t ^ 2) (hN : ∀ t, N (i t) = t ^ 2)
    (hn : ∀ w, Supported T w → Supported S (N w))
    (hker : ∀ w, Supported T w → ∀ z, N w = z ^ 2 →
      ∃ b, Supported S b ∧ ∃ t : Eˣ, w = i b * t ^ 2)
    (m : ℕ) (u : Fin m → Kˣ) (hs : ∀ j, Supported S (u j))
    (sep : ∀ j k, ∀ t : Eˣ, ∀ e f : Bool,
      u j * (if e then a else 1) = u k * (if f then a else 1) * N t → j = k)
    (hsize : (2 ^ (Units.rank K + 1 + S.card)) ^ 2 ≤
      2 * m * 2 ^ (Units.rank E + 1 + T.card)) : ∃ t, a = N t := by
  classical
  by_contra hno
  obtain ⟨t0, ht⟩ := hsq
  let M := 2 ^ (Units.rank K + 1 + S.card)
  let R := 2 ^ (Units.rank E + 1 + T.card)
  obtain ⟨s, hs'⟩ := few S
  obtain ⟨v, hv, hv'⟩ := many T
  let X := (Fin m × Bool) × Fin R
  let w (x : X) := u x.1.1 * (if x.1.2 then a else 1) * N (v x.2)
  have hw (x : X) : Supported S (w x) := by
    apply Supported.mul' _ (hn _ (hv' _))
    apply Supported.mul' (hs _)
    split
    · exact ha
    · intro P _; simp [ord_eq_valuationOfNeZero]
  choose r y hy using fun x => hs' (w x) (hw x)
  have he (x z : X) (eq : r x = r z) : x.1 = z.1 ∧
      ∃ b, Supported S b ∧ ∃ t : Eˣ, v x.2 / v z.2 = i b * t ^ 2 := by
    let t := (v z.2 / v x.2) * i (y x / y z)
    have ee : u x.1.1 * (if x.1.2 then a else 1) =
        u z.1.1 * (if z.1.2 then a else 1) * N t := by
      have e := hy x
      rw [eq] at e
      have f := hy z
      unfold w at e f
      unfold t; rw [map_mul, map_div, hN]
      rw [← eq_div_iff_mul_eq'] at e f
      rw [e, f]; apply Additive.ofMul.injective; simp only [sq, ofMul_mul, ofMul_div]; abel
    have ej := sep _ _ _ _ _ ee
    rw [ej, mul_assoc] at ee
    have eb := mul_left_cancel ee
    have ef : x.1.2 = z.1.2 := by
      cases e1 : x.1.2 <;> cases e2 : z.1.2 <;> try rfl
      · rw [e1, e2, ite_eq_right (by decide), ite_eq_left rfl] at eb
        apply False.elim; apply hno; refine ⟨t⁻¹, ?_⟩
        rw [map_inv, eq_inv_iff_mul_eq_one]; exact eb.symm
      · rw [e1, e2, ite_eq_left rfl, ite_eq_right (by decide), one_mul] at eb
        exact (hno ⟨_, eb⟩).elim
    refine ⟨Prod.ext ej ef, hker _ ((hv' _).div' (hv' _)) (y x / y z) ?_⟩
    rw [ef] at eb
    have h1 : N t = 1 := mul_left_cancel (show _ * N t = _ * (1 : Kˣ) by rw [← eb, mul_one])
    unfold t at h1
    rw [map_mul, map_div, hN] at h1
    rw [map_div]
    exact (inv_div _ _).symm.trans (eq_inv_of_mul_eq_one_right h1).symm
  have rep (x : X) : ∃ z, r z = r x := ⟨x, rfl⟩
  let z (x) := (rep x).choose
  have hz (x) : r x = r (z x) := (rep x).choose_spec.symm
  have hz' (x l) (eq : r x = r l) : z x = z l := by
    let p (k : Set.range r) := k.prop.choose
    exact congrArg p (Subtype.ext eq : (⟨r x, Set.mem_range_self x⟩ : Set.range r) =
      ⟨r l, Set.mem_range_self l⟩)
  choose b hb t ht' using fun x => (he x (z x) (hz x)).2
  let B (x : X) (c : Bool) := b x * if c then d else 1
  have hB (x : X) (c : Bool) : Supported S (B x c) := by
    apply Supported.mul' (hb x)
    split; exact hd; intro P _; simp [ord_eq_valuationOfNeZero]
  choose f l hl using fun x c => hs' _ (hB x c)
  have nn (x c) : v x.2 / v (z x).2 = i (s (f x c)) *
      (i (l x c) * t x / (if c then t0 else 1)) ^ 2 := by
    have e := eq_div_iff_mul_eq'.mpr (hl x c).symm
    rw [ht', e, map_div, map_pow]
    unfold B
    cases c <;> simp [ht] <;> (apply Additive.ofMul.injective; simp only [sq, ofMul_mul, ofMul_div]; abel)
  have inj : Function.Injective (fun p : X × Bool => (r p.1, f p.1 p.2)) := by
    rintro ⟨x, c⟩ ⟨l', c'⟩ eq
    obtain ⟨e1, e2⟩ := Prod.mk.inj eq
    have e := nn x c
    rw [hz' _ _ e1, e2] at e
    have e3 : x.2 = l'.2 := by
      apply hv _ _ ((i (l x c) * t x / (if c then t0 else 1)) /
        (i (l l' c') * t l' / (if c' then t0 else 1)))
      rw [div_eq_iff_eq_mul] at e
      have ee := div_eq_iff_eq_mul.mp (nn l' c')
      rw [e, ee]; apply Additive.ofMul.injective; simp only [sq, ofMul_mul, ofMul_div]; abel
    have e4 : x = l' := Prod.ext (he _ _ e1).1 e3
    subst l'
    suffices c = c' by rw [this]
    cases c <;> cases c' <;> try rfl
    · have h0 := hl x false
      rw [e2] at h0
      apply False.elim; apply hns (l x true / l x false)
      have h1 := hl x true
      simp only [B, Bool.false_eq_true, ite_false, ite_true, mul_one] at h0 h1
      exact mul_left_cancel
          (show b x * d = b x * (l x true / l x false) ^ 2 by rw [h1, h0]; apply Additive.ofMul.injective; simp only [sq, ofMul_mul, ofMul_div]; abel)
    · have h0 := hl x false
      rw [← e2] at h0
      apply False.elim; apply hns (l x true / l x false)
      have h1 := hl x true
      simp only [B, Bool.false_eq_true, ite_false, ite_true, mul_one] at h0 h1
      exact mul_left_cancel
          (show b x * d = b x * (l x true / l x false) ^ 2 by rw [h1, h0]; apply Additive.ofMul.injective; simp only [sq, ofMul_mul, ofMul_div]; abel)
  have card := Nat.card_le_card_of_injective _ inj
  simp only [X, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool] at card
  change m * 2 * R * 2 ≤ M * M at card
  change M ^ 2 ≤ 2 * m * R at hsize
  rw [sq, mul_comm 2 m] at hsize
  have hm : 0 < M * M := by unfold M; positivity
  omega
open scoped Classical
private def Rich (S : Finset (PrimeAt K)) := ∀ P ∉ S,
  ∃ x : Kˣ, Supported (insert P S) x ∧ ord P x = 1

private theorem rich_exists (K : Type) [Field K] [NumberField K] :
    ∃ S : Finset (PrimeAt K), Rich S := by
  classical
  choose r hr using fun c : ClassGroup (𝓞 K) => ClassGroup.mk0_surjective c
  let B := ⋃ c, {P : PrimeAt K | P.asIdeal ∣ (r c).val}
  have hf : B.Finite := Set.finite_iUnion fun c => Ideal.finite_factors
    (nonZeroDivisors.ne_zero (r c).prop)
  let S := hf.toFinset
  have es (P : PrimeAt K) (hp : P ∉ S) (c) : ¬ P.asIdeal ∣ (r c).val :=
    fun h => hp (hf.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨c, h⟩))
  refine ⟨S, ?_⟩
  intro P hp
  let p : nonZeroDivisors (Ideal (𝓞 K)) := ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩
  let c := (ClassGroup.mk0 p)⁻¹
  have he : ClassGroup.mk0 (p * r c) = 1 := by rw [map_mul, hr]; exact mul_inv_cancel _
  have h : Submodule.IsPrincipal (P.asIdeal * (r c).val) :=
    (ClassGroup.mk0_eq_one_iff (p * r c).prop).mp he
  let a := Submodule.IsPrincipal.generator (P.asIdeal * (r c).val)
  have ha : Ideal.span {a} = P.asIdeal * (r c).val :=
      Submodule.IsPrincipal.span_singleton_generator _
  have ha0 : a ≠ 0 := by
    intro e
    rw [e, Ideal.span_singleton_eq_bot.mpr rfl] at ha
    exact (nonZeroDivisors.ne_zero (p * r c).prop) ha.symm
  let x := Units.mk0 (a : K) (by exact fun h => ha0 (Subtype.ext h))
  have hv (Q : PrimeAt K) : WithZero.exp (-ord Q x) = Q.intValuation a := by
    rw [ord_eq_valuationOfNeZero, neg_neg, ← HeightOneSpectrum.valuation_of_algebraMap (K := K)]
    exact Q.valuationOfNeZero_eq x
  have iff' (Q : PrimeAt K) (n : ℕ) :
      (n : ℤ) ≤ ord Q x ↔ Q.asIdeal ^ n ∣ P.asIdeal * (r c).val := by
    rw [← ha, ← Q.intValuation_le_pow_iff_dvd, ← hv, WithZero.exp_le_exp, neg_le_neg_iff]
  have pos (Q : PrimeAt K) : 0 ≤ ord Q x := by simpa using (iff' Q 0).mpr (by simp)
  refine ⟨x, ?_, ?_⟩
  · intro Q hQ
    simp only [mem_insert, not_or] at hQ
    by_contra hn
    have h1 := (iff' Q 1).mp (by have := pos Q; omega)
    rw [pow_one] at h1
    have h2 := (Q.prime.dvd_mul.mp h1).resolve_right (es Q hQ.2 c)
    exact hQ.1 (HeightOneSpectrum.ext (P.isMaximal.eq_of_le Q.isPrime.ne_top
      (Ideal.dvd_iff_le.mp h2)).symm)
  · have h1 := (iff' P 1).mpr (by rw [pow_one]; exact dvd_mul_right _ _)
    have h2 : ¬(2 : ℤ) ≤ ord P x := by
      intro h2
      have e := (iff' P 2).mp (by simpa using h2)
      rw [sq, mul_dvd_mul_iff_left P.ne_bot] at e
      exact es P hp c e
    omega

private theorem adjust {S R : Finset (PrimeAt K)} (hs : Rich S) (x : Kˣ)
    (he : ∀ P ∉ S, Even (ord P x)) (hr : Supported (R ∪ S) x) :
    ∃ y z, Supported S y ∧ x = y * z ^ 2 := by
  classical
  induction R using Finset.induction_on generalizing x with
  | empty => exact ⟨x, 1, by simpa using hr, by simp⟩
  | @insert P R hn ih =>
    by_cases hp : P ∈ S
    · rw [insert_union, insert_eq_of_mem (mem_union_right _ hp)] at hr
      exact ih x he hr
    obtain ⟨w, hw, hw1⟩ := hs _ hp
    obtain ⟨n, hn⟩ := he P hp
    let a := x * (w ^ (-n)) ^ 2
    have h (Q) : ord Q a = ord Q x - (n * ord Q w + n * ord Q w) := by
      unfold a; rw [mul, sq, mul, ord_zpow]; ring
    have ha : Supported (R ∪ S) a := by
      intro Q hQ
      rw [h]
      by_cases eq : Q = P
      · subst Q; rw [hn, hw1]; ring
      rw [hw Q (by simp [eq, (not_or.mp (mt mem_union.mpr hQ)).2]),
        hr Q (by simpa [insert_union, eq] using hQ)]; ring
    obtain ⟨y, z, hy, hz⟩ := ih a (fun Q hQ => by rw [h]; exact (he _ hQ).sub ⟨_, rfl⟩) ha
    refine ⟨y, z * w ^ n, hy, ?_⟩
    unfold a at hz
    rw [mul_pow, ← mul_assoc, ← hz, zpow_neg, inv_pow, inv_mul_cancel_right]

private theorem finite_support (x : Kˣ) : ∃ S : Finset (PrimeAt K), Supported S x := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (𝓞 K) (x : K)
  have ha : a ≠ 0 := by intro e; rw [e, map_zero, zero_div] at h; exact x.ne_zero h.symm
  have ff (c : 𝓞 K) (hn : c ≠ 0) : {Q : PrimeAt K | c ∈ Q.asIdeal}.Finite := by
    simpa only [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] using
      Ideal.finite_factors (I := Ideal.span {c}) (by simpa using hn)
  let hf := (ff a ha).union (ff b (nonZeroDivisors.ne_zero hb))
  refine ⟨hf.toFinset, ?_⟩
  intro P hp
  rw [hf.mem_toFinset] at hp
  change ¬ (a ∈ P.asIdeal ∨ b ∈ P.asIdeal) at hp
  have he : P.valuation K (x : K) = 1 := by
    rw [← h, map_div₀, P.valuation_eq_one_iff_notMem.mpr (not_or.mp hp).1,
      P.valuation_eq_one_iff_notMem.mpr (not_or.mp hp).2, div_one]
  rw [← P.valuationOfNeZero_eq] at he
  have e : P.valuationOfNeZero x = 1 := WithZero.coe_injective he
  rw [ord_eq_valuationOfNeZero, e]; rfl

variable [Algebra K E] [IsGalois K E]
private abbrev up (K E : Type) [Field K] [Field E] [Algebra K E] : Kˣ →* Eˣ :=
  Units.map (algebraMap K E).toMonoidHom
private abbrev norm (K E : Type) [Field K] [Field E] [Algebra K E] : Eˣ →* Kˣ :=
  Units.map (Algebra.norm K (S := E))
/-- Every height-one prime of `E` is unramified over `K`. -/
def Unram (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E] :=
  ∀ Q : PrimeAt E, Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal

private theorem above (E : Type) [Field E] [NumberField E] [Algebra K E] (P : PrimeAt K) :
    ∃ Q : PrimeAt E, Q.under (𝓞 K) = P := by
  obtain ⟨Q, hQ, hp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral P.asIdeal (S := 𝓞 E)
  exact ⟨⟨Q, hQ.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int Q⟩, HeightOneSpectrum.ext
    ((Ideal.liesOver_iff _ _).mp hp).symm⟩

private theorem ord_up (hu : Unram K E) (Q : PrimeAt E) (x : Kˣ) :
    ord Q (up K E x) = ord (Q.under (𝓞 K)) x := by
  have _ := hu Q
  let P := Q.under (𝓞 K)
  have _ : Q.asIdeal.LiesOver P.asIdeal := (Ideal.liesOver_iff _ _).mpr rfl
  have e := HeightOneSpectrum.valuation_liesOver E P Q (x : K)
  rw [Ideal.ramificationIdx_eq_one, pow_one, ← P.valuationOfNeZero_eq,
    show algebraMap K E (x : K) = (up K E x : E) from rfl, ← Q.valuationOfNeZero_eq,
    WithZero.coe_inj] at e
  rw [ord_eq_valuationOfNeZero, ord_eq_valuationOfNeZero, ← e]

private theorem norm_formula (g : E ≃ₐ[K] E) (hg : g ≠ 1) (hall : ∀ f, f = 1 ∨ f = g) (x : Eˣ) :
    algebraMap K E (norm K E x : K) = (x : E) * g (x : E) := by
  have hh : (univ : Finset (E ≃ₐ[K] E)) = {1, g} := by ext f; simp [hall f]
  change algebraMap K E (Algebra.norm K (x : E)) = _
  rw [Algebra.norm_eq_prod_automorphisms, hh, prod_insert (by simp [Ne.symm hg]), prod_singleton]
  rfl

private theorem norm_up (g : E ≃ₐ[K] E) (hg : g ≠ 1) (hall : ∀ f, f = 1 ∨ f = g) (x : Kˣ) :
    norm K E (up K E x) = x ^ 2 := by
  apply Units.ext
  apply (algebraMap K E).injective
  rw [norm_formula g hg hall, Units.val_pow_eq_pow_val, map_pow, sq]
  change algebraMap K E (x : K) * g (algebraMap K E (x : K)) = _
  rw [g.commutes]

private theorem kernel_step (g : E ≃ₐ[K] E) (hg : g ≠ 1) (hall : ∀ f, f = 1 ∨ f = g)
    (w : Eˣ) (z : Kˣ) (h : norm K E w = z ^ 2) :
    ∃ b : Kˣ, ∃ v : Eˣ, up K E b = w * v ^ 2 := by
  let u := up K E z
  by_cases he : w+ (u : E) = 0
  · refine ⟨-z, 1, Units.ext ?_⟩
    rw [one_pow, mul_one, eq_comm, eq_neg_of_add_eq_zero_left he]
    change -(algebraMap K E (z : K)) = algebraMap K E (-(z : K))
    rw [map_neg]
  let t : Eˣ := Units.mk0 _ he
  let v := t / w
  let a := w * v ^ 2
  have he' : g (w : E) = (u : E) ^ 2 / (w : E) := by
    have h' := norm_formula g hg hall w
    rw [h, Units.val_pow_eq_pow_val, map_pow] at h'
    rw [eq_div_iff w.ne_zero, mul_comm]; exact h'.symm
  have hu : g (u : E) = (u : E) := g.commutes _
  have e : g (a : E) = (a : E) := by
    have e' : (a : E) = (w : E) * (((w : E) + (u : E)) / (w : E)) ^ 2 := by
      unfold a v; rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val]; rfl
    rw [e', map_mul, map_pow, map_div₀, map_add, he', hu]
    field_simp; ring
  obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (a : E)).mpr (fun f => by
    rcases hall f with rfl | rfl; rfl; exact e)
  have hb' : b ≠ 0 := fun h => a.ne_zero (by rw [← hb, h, map_zero])
  exact ⟨Units.mk0 b hb', v, Units.ext hb⟩

private theorem norm_kernel (g : E ≃ₐ[K] E) (hg : g ≠ 1) (hall : ∀ f, f = 1 ∨ f = g)
    (hu : Unram K E) {S : Finset (PrimeAt K)} (hs : Rich S)
    {T : Finset (PrimeAt E)} (ht : ∀ Q ∈ T, Q.under (𝓞 K) ∈ S)
    (w : Eˣ) (hw : Supported T w) (z : Kˣ) (h : norm K E w = z ^ 2) :
    ∃ b, Supported S b ∧ ∃ t : Eˣ, w = up K E b * t ^ 2 := by
  obtain ⟨b, v, hv⟩ := kernel_step g hg hall w z h
  have he (P : PrimeAt K) (hp : P ∉ S) : Even (ord P b) := by
    obtain ⟨Q, rfl⟩ := above E P
    rw [← ord_up hu, hv, mul, hw Q (fun hq => hp (ht Q hq)), zero_add, sq, mul]
    exact ⟨_, rfl⟩
  obtain ⟨R, hR⟩ := finite_support b
  obtain ⟨c, u, hc,
      hb⟩ := adjust (R := R) hs b he (fun P hp => hR P (fun hP => hp (mem_union_left _ hP)))
  rw [hb, map_mul, map_pow] at hv
  refine ⟨c, hc, up K E u / v, ?_⟩
  rw [div_pow, ← mul_div_assoc, hv, mul_div_cancel_right]

open scoped Pointwise

private theorem moved_under (g : E ≃ₐ[K] E) (P : PrimeAt E) :
    (translate g P).under (𝓞 K) = P.under (𝓞 K) :=
  HeightOneSpectrum.ext (Ideal.under_smul (𝓞 K) P.asIdeal g)

private theorem ord_moved (g : E ≃ₐ[K] E) (P : PrimeAt E) (x : Eˣ) :
    ord (translate g P) (g • x) = ord P x := by
  rw [show g • x = act g x from Units.ext rfl]
  exact ord_translate g P x

private theorem transitive (P Q : PrimeAt E) (hp : P.under (𝓞 K) = Q.under (𝓞 K)) :
    ∃ g : E ≃ₐ[K] E, translate g P = Q := by
  have _ : P.asIdeal.LiesOver (P.under (𝓞 K)).asIdeal := (Ideal.liesOver_iff _ _).mpr rfl
  have _ : Q.asIdeal.LiesOver (P.under (𝓞 K)).asIdeal := (Ideal.liesOver_iff _ _).mpr
    (congrArg HeightOneSpectrum.asIdeal hp)
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (P.under (𝓞 K)).asIdeal
    P.asIdeal Q.asIdeal (E ≃ₐ[K] E)
  exact ⟨g, HeightOneSpectrum.ext hg⟩

/-- At most one prime of `E` lies over `P`. -/
def Inert (E : Type) [Field E] [NumberField E] [Algebra K E] (P : PrimeAt K) :=
  ∀ Q R : PrimeAt E, Q.under (𝓞 K) = P → R.under (𝓞 K) = P → Q = R

private def EvenAt (E : Type) [Field E] [NumberField E] [Algebra K E] (a : Kˣ) :=
  ∀ P : PrimeAt K, Inert E P → Even (ord P a)

private theorem norm_ord (g : E ≃ₐ[K] E) (hg : g ≠ 1) (hall : ∀ f, f = 1 ∨ f = g)
    (hu : Unram K E) (Q : PrimeAt E) (x : Eˣ) :
    ord (Q.under (𝓞 K)) (norm K E x) = ord Q x + ord (translate g Q) x := by
  have hv : up K E (norm K E x) = x * (g • x) := Units.ext (norm_formula g hg hall x)
  rw [← moved_under g Q, ← ord_up hu, hv, mul, ord_moved, add_comm]

private theorem even_norm (g : E ≃ₐ[K] E) (hg : g ≠ 1) (hall : ∀ f, f = 1 ∨ f = g)
    (hu : Unram K E) (x : Eˣ) : EvenAt E (norm K E x) := by
  intro P hp
  obtain ⟨Q, rfl⟩ := above E P
  rw [norm_ord g hg hall hu, hp (translate g Q) Q (moved_under _ _) rfl]
  exact ⟨_, rfl⟩

private theorem over_count (g : E ≃ₐ[K] E) (hall : ∀ f, f = 1 ∨ f = g) (S : Finset (PrimeAt K)) :
    ∃ T : Finset (PrimeAt E), (∀ Q, Q ∈ T ↔ Q.under (𝓞 K) ∈ S) ∧
      2 * S.card ≤ T.card + (S.filter (Inert E)).card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert P S hp ih =>
    obtain ⟨T, ht, hh⟩ := ih
    obtain ⟨Q, hQ⟩ := above E P
    have ha : Q ∉ T := by rw [ht, hQ]; exact hp
    have hb : translate g Q ∉ T := by rw [ht, moved_under, hQ]; exact hp
    have h1 : ∀ R : PrimeAt E, R.under (𝓞 K) = P ↔ R = Q ∨ R = translate g Q := by
      intro R
      constructor
      · intro h
        obtain ⟨f, he⟩ := transitive Q R (hQ.trans h.symm)
        rcases hall f with rfl | rfl
        · left; rw [← he]; exact HeightOneSpectrum.ext (one_smul _ _)
        · exact Or.inr he.symm
      · rintro (rfl | rfl); exact hQ; exact (moved_under _ _).trans hQ
    refine ⟨insert Q (insert (translate g Q) T), by simp [ht, h1, or_assoc], ?_⟩
    rw [card_insert_of_notMem hp, filter_insert]
    by_cases he : Inert E P
    · have e := he (translate g Q) Q ((moved_under _ _).trans hQ) hQ
      rw [e, insert_idem, card_insert_of_notMem ha, ite_eq_left he,
          card_insert_of_notMem (by simp [hp])]
      omega
    · have e : Q ≠ translate g Q := by
        intro h
        apply he
        intro R R' hR hR'
        rw [h1, ← h, or_self] at hR hR'
        exact hR.trans hR'.symm
      rw [ite_eq_right he, card_insert_of_notMem (by simp [e, ha]), card_insert_of_notMem hb]; omega

/-- Units supported on some `S ⊇ R` realize at least half of the parity patterns at the inert
primes of `S`. -/
def First (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] :=
  ∀ R : Finset (PrimeAt K), ∃ S : Finset (PrimeAt K), R ⊆ S ∧
    ∃ (m : ℕ) (u : Fin m → Kˣ), 2 ^ (S.filter (Inert E)).card ≤ 2 * m ∧
      (∀ j, ∀ P ∉ S, ord P (u j) = 0) ∧
        ∀ j k, (∀ P : PrimeAt K, Inert E P → Even (ord P (u j / u k))) → j = k

private theorem quadratic_generator (g : E ≃ₐ[K] E) (hg : g ≠ 1) (hall : ∀ f, f = 1 ∨ f = g) :
    ∃ d : Kˣ, (∀ z : Kˣ, d ≠ z ^ 2) ∧ ∃ t : Eˣ, up K E d = t ^ 2 := by
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ x := by by_contra! h; exact hg (AlgEquiv.ext h)
  let t := g x - x
  have ht : t ≠ 0 := sub_ne_zero.mpr hx
  have hg' : g * g = 1 := (hall _).resolve_right (fun e => hg (mul_right_cancel
    (e.trans (one_mul g).symm)))
  have hv : g t = -t := by
    unfold t; rw [map_sub, ← AlgEquiv.mul_apply, hg', AlgEquiv.one_apply, neg_sub]
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (t ^ 2)).mpr (fun f => by
    rcases hall f with rfl | rfl
    · rfl
    · rw [map_pow, hv, neg_sq])
  have ha0 : a ≠ 0 := fun h => pow_ne_zero 2 ht (by rw [← ha, h, map_zero])
  refine ⟨Units.mk0 a ha0, ?_, Units.mk0 t ht,
      Units.ext (by rw [Units.val_pow_eq_pow_val]; exact ha)⟩
  intro z he
  have he' : a = (z : K) ^ 2 := by simpa using congrArg Units.val he
  rw [he', map_pow] at ha
  have hz := g.commutes (z : K)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with e | e <;> rw [e] at hz
  · exact ht (by linear_combination (hv - hz) / 2)
  · rw [map_neg] at hz; exact ht (by linear_combination (hv + hz) / 2)

private theorem rank_eq (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    Units.rank K + 1 = Module.finrank ℚ K := by
  rw [Units.rank, Nat.sub_add_cancel (Fintype.card_pos (α := InfinitePlace K)),
    IsTotallyReal.finrank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]

private theorem norm_main (g : E ≃ₐ[K] E) (hg : g ≠ 1) (hall : ∀ f, f = 1 ∨ f = g)
    (hu : Unram K E) (hf : First K E) (a : Kˣ) (ha : EvenAt E a) :
    ∃ t, a = norm K E t := by
  obtain ⟨d, hns, hsq⟩ := quadratic_generator g hg hall
  obtain ⟨R, hr⟩ := rich_exists K
  obtain ⟨A, hA⟩ := finite_support a
  obtain ⟨D, hD⟩ := finite_support d
  obtain ⟨S, hS, m, u, hbound, hs, hsep⟩ := hf (R ∪ A ∪ D)
  obtain ⟨T, hT, ht⟩ := over_count g hall S
  have hR : Rich S := by
    intro P hp
    have e (Q) (h : Q ∉ S) : Q ∉ R := fun hQ => h (hS (by simp [hQ]))
    obtain ⟨x, hx, ho⟩ := hr P (e _ hp)
    refine ⟨x, ?_, ho⟩
    intro Q hQ
    rw [mem_insert, not_or] at hQ
    exact hx Q (by simp [hQ.1, e Q hQ.2])
  apply count_norm S T (up K E) (norm K E) a d
    (fun P hp => hA P (fun h => hp (hS (by simp [h]))))
    (fun P hp => hD P (fun h => hp (hS (by simp [h])))) hns hsq (norm_up g hg hall) _
    (norm_kernel g hg hall hu hR (fun Q => (hT Q).mp)) m u hs
  · intro j k t e f he
    apply hsep
    intro P hp
    have h0 : ord P 1 = 0 := by simp [ord_eq_valuationOfNeZero]
    have he' : Even (ord P (if e then a else 1)) := by split; exact ha P hp; rw [h0]; exact ⟨0, rfl⟩
    have hf' : Even (ord P (if f then a else 1)) := by split; exact ha P hp; rw [h0]; exact ⟨0, rfl⟩
    have hnt := even_norm g hg hall hu t P hp
    have h := congrArg (ord P) he
    rw [mul, mul, mul] at h
    rw [div_eq_mul_inv, mul, show ord P (u k)⁻¹ = -ord P (u k) by simp [ord_eq_valuationOfNeZero]]
    obtain ⟨b, hb⟩ := he'; obtain ⟨c, hc⟩ := hf'; obtain ⟨v, hv⟩ := hnt
    exact ⟨c + v - b, by omega⟩
  · have hcard : Module.finrank K E = 2 := by
      rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← Finset.card_univ,
        show (univ : Finset (E ≃ₐ[K] E)) = {1, g} by ext f; simp [hall f]]
      simp [hg, Ne.symm hg]
    apply le_trans _ (Nat.mul_le_mul_right _ hbound)
    rw [← pow_mul, ← pow_add, rank_eq K, rank_eq E, ← Module.finrank_mul_finrank ℚ K E, hcard]
    apply Nat.pow_le_pow_right (by decide); omega
  · intro w hw P hp
    obtain ⟨Q, rfl⟩ := above E P
    rw [norm_ord g hg hall hu, hw Q (by rwa [hT]), hw _ (by rwa [hT, moved_under]), zero_add]

open IntermediateField

/-- `First` holds for every unramified quadratic extension of totally real fields. -/
def FirstAll : Prop := ∀ (F L : Type) [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] [IsGalois F L] [IsTotallyReal F] [IsTotallyReal L],
    Module.finrank F L = 2 → Unram F L → First F L

private theorem base_unram (hu : Unram K E) (A : IntermediateField K E) : Unram A E := by
  intro Q
  have _ := hu Q
  exact Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 K) Q.asIdeal

private theorem below_unram {F L M : Type} [Field F] [Field L] [Field M]
    [NumberField F] [NumberField L] [NumberField M] [Algebra F L] [Algebra L M]
    [Algebra F M] [IsScalarTower F L M] (hu : Unram F M) : Unram F L := by
  intro P
  obtain ⟨Q, hQ, hp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral P.asIdeal (S := 𝓞 M)
  have _ : Algebra.IsUnramifiedAt (𝓞 F) Q := hu ⟨Q, hQ.isPrime,
      Ideal.IsMaximal.ne_bot_of_isIntegral_int Q⟩
  exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 F) P.asIdeal Q

private theorem tower_inert {F L M : Type} [Field F] [Field L] [Field M]
    [NumberField F] [NumberField L] [NumberField M] [Algebra F L] [Algebra L M]
    [Algebra F M] [IsScalarTower F L M] [IsTotallyReal F] [IsTotallyReal L] [IsTotallyReal M]
    [IsGalois F M] [IsGalois L M] (P : PrimeAt F) (R : PrimeAt M) (hr : R.under (𝓞 F) = P)
    (hp : Inert L P) (g : M ≃ₐ[F] M) : ∃ b : M ≃ₐ[L] M, translate b (translate g R) = R := by
  have e (Q : PrimeAt M) : (Q.under (𝓞 L)).under (𝓞 F) = Q.under (𝓞 F) :=
    HeightOneSpectrum.ext (Ideal.under_under _)
  apply transitive
  apply hp
  · rw [e, moved_under, hr]
  · rw [e, hr]

set_option maxHeartbeats 1500000 in
-- Several field towers and fixed fields are elaborated together.
/-- Given `FirstAll`, a `J`-fixed unit that is even at each prime fixed by some element of
`J \ H` is a norm `z * t z`. -/
theorem global_norm (hf : FirstAll) (hu : Unram K E)
    (H J : Subgroup (E ≃ₐ[K] E)) (hj : H ≤ J) (hi : H.relIndex J = 2)
    (t : E ≃ₐ[K] E) (ht : t ∈ J) (ht' : t ∉ H) (a : Eˣ) (ha : ∀ g ∈ J, g (a : E) = a)
    (hv : ∀ P : PrimeAt E, ∀ x ∈ J, x ∉ H → x • P.asIdeal = P.asIdeal → Even (ord P a)) :
    ∃ z : Eˣ, (∀ g ∈ H, g (z : E) = z) ∧ (a : E) = z * t (z : E) := by
  let A := fixedField J
  let B := fixedField H
  have hle : A ≤ B := fixedField_le hj
  letI : Algebra A B := (inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsTotallyReal A := IsTotallyReal.of_algebra A E
  have _ : IsTotallyReal B := IsTotallyReal.of_algebra B E
  have _ : IsGalois A E := IsGalois.tower_top_of_isGalois K A E
  have _ : IsGalois B E := IsGalois.tower_top_of_isGalois K B E
  have _ : Module.Free A B := Module.Free.of_divisionRing A B
  have _ : Module.Free B E := Module.Free.of_divisionRing B E
  have hd : Module.finrank A B = 2 := by
    apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := B) (M := E))
    rw [Module.finrank_mul_finrank, finrank_fixedField_eq_card, finrank_fixedField_eq_card]
    have e := H.relIndex_mul_card J
    rw [hi, inf_eq_left.mpr hj] at e
    exact e.symm
  have _ : Algebra.IsQuadraticExtension A B := ⟨hd⟩
  have un := base_unram hu A
  have un' : Unram A B := below_unram (L := B) un
  let g : E ≃ₐ[A] E := {t.toRingEquiv with
    commutes' := fun z => (mem_fixedField_iff J z.val).mp z.prop t ht}
  let σ := g.restrictNormal B
  have he (x : B) : (σ x : E) = t (x : E) := g.restrictNormal_commutes B x
  have hs : σ ≠ 1 := by
    intro h
    apply ht'
    rw [← fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have e := he ⟨x, hx⟩
    rw [h] at e
    exact e.symm
  have hall : ∀ f, f = 1 ∨ f = σ := by
    have e : ({1, σ} : Finset (B ≃ₐ[A] B)) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hd]
      simp [hs, Ne.symm hs]
    intro f
    simpa using (show f ∈ ({1, σ} : Finset (B ≃ₐ[A] B)) by rw [e]; simp)
  let a' : A := ⟨a.val, (mem_fixedField_iff J _).mpr ha⟩
  let y := Units.mk0 a' (show a' ≠ 0 from fun h => a.ne_zero (congrArg Subtype.val h))
  have hy : up A E y = a := Units.ext rfl
  have hv' : EvenAt B y := by
    intro P hp
    obtain ⟨R, hR⟩ := above E P
    obtain ⟨b, hb⟩ := tower_inert P R hR hp g
    let s : E ≃ₐ[K] E := b.restrictScalars K
    have hsb (z : B) : s (z : E) = (z : E) := b.commutes z
    have hsm : s ∈ H := by
      rw [← fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
      exact fun z hz => hsb ⟨z, hz⟩
    have hn : s * t ∉ H := by rwa [H.mul_mem_cancel_left hsm]
    have hm : (s * t) • R.asIdeal = R.asIdeal := by
      rw [mul_smul]
      exact congrArg HeightOneSpectrum.asIdeal hb
    rw [← hR, ← ord_up un, hy]
    exact hv R _ (J.mul_mem (hj hsm) ht) hn hm
  obtain ⟨z, hz⟩ := norm_main σ hs hall un' (hf A B hd un') y hv'
  refine ⟨up B E z, fun f h => (mem_fixedField_iff H _).mp z.val.prop f h, ?_⟩
  have hr := norm_formula σ hs hall z
  rw [← hz] at hr
  have ee := congrArg (algebraMap B E) hr
  rw [map_mul] at ee
  exact ee.trans (congrArg (fun r : E => (z.val : E) * r) (he z.val))

end

end MathlibExt.NumberTheory.MartinetTotallyRealTowers.Internal.SUnits

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.MethodOfTypes
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Probability.IIDRepeatProbability
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith

namespace InformationTheory

open Finset
open MathlibExt.InformationTheory.MethodOfTypes (seqType empirical sum_empirical)
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)
open scoped BigOperators ENNReal

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

private def prefixMass {n k : ℕ} (hk : k ≤ n) (F : (Fin n → A) → ℝ)
    (y : Fin k → A) : ℝ :=
  ∑ x, F x * (if ∀ i, x (Fin.castLE hk i) = y i then 1 else 0)

private def productMix {J : Type*} [Fintype J] {k : ℕ}
    (w : J → ℝ) (q : J → A → ℝ) (y : Fin k → A) : ℝ :=
  ∑ j, w j * ∏ i, q j (y i)

private def distinctFraction (n k : ℕ) : ℝ :=
  (n.descFactorial k : ℝ) / (n : ℝ)^k

private lemma prefix_total {n k : ℕ} (hk : k ≤ n) (F : (Fin n → A) → ℝ)
    (hF : ∑ x, F x = 1) :
    ∑ y, prefixMass hk F y = 1 := by
  classical
  have hword (x : Fin n → A) :
      (∑ y : Fin k → A, if ∀ i, x (Fin.castLE hk i) = y i then (1:ℝ) else 0) = 1 := by
    let v := fun i : Fin k => x (Fin.castLE hk i)
    have he (y : Fin k → A) : (∀ i, x (Fin.castLE hk i) = y i) ↔ v = y :=
      ⟨fun h => funext h, fun h => congrFun h⟩
    simp_rw [he]
    simp
  unfold prefixMass
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hword, mul_one, hF]

omit [DecidableEq A] in
private lemma mix_total {J : Type*} [Fintype J] (k : ℕ) (w : J → ℝ)
    (q : J → A → ℝ) (hw : ∑ j, w j = 1) (hq : ∀ j, ∑ a, q j a = 1) :
    ∑ y : Fin k → A, productMix w q y = 1 := by
  classical
  have hprod (j : J) : (∑ y : Fin k → A, ∏ i, q j (y i)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (a : A) => q j a)]
    simp [hq]
  unfold productMix
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hprod, mul_one, hw]

private lemma minorize {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (F : (Fin n → A) → ℝ) (h₀ : ∀ x, 0 ≤ F x)
    (hsym : ∀ x (σ : Equiv.Perm (Fin n)), F (x ∘ σ) = F x) (y : Fin k → A) :
    distinctFraction n k * prefixMass hk F y ≤
      productMix F (fun x => empirical (seqType x)) y := by
  classical
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hN : 0 < (n:ℝ)^k := pow_pos hn' _
  let f := fun (j : Fin k → Fin n) => ∑ x, F x * (if x ∘ j = y then 1 else 0)
  let inj := Finset.univ.filter (fun j : Fin k → Fin n => Function.Injective j)
  have total : (∑ j, f j) = productMix F (fun x => empirical (seqType x)) y * (n:ℝ)^k := by
    dsimp only [f,productMix];rw [Finset.sum_comm,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro x _;rw [← Finset.mul_sum,mul_assoc]
    congr 1
    have atom (i : Fin k) : empirical (seqType x) (y i) =
        (∑ t : Fin n, if x t=y i then (1:ℝ) else 0)/(n:ℝ) := by
      rw [empirical, Finset.sum_boole, MathlibExt.InformationTheory.MethodOfTypes.count_seqType,
        Fintype.card_subtype]
    simp_rw [atom];rw [Finset.prod_div_distrib];simp only [Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,div_mul_cancel₀ _ hN.ne']
    rw [Fintype.prod_sum];apply Finset.sum_congr rfl;intro j _
    by_cases e : x ∘ j=y
    · have h (i : Fin k) : x (j i)=y i := congrFun e i
      simp [e,h]
    · have ne : ∃ i, x (j i) ≠ y i := Classical.not_forall.mp (fun h => e (funext h))
      obtain ⟨i,hi⟩ := ne;rw [ite_eq_right e,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
  have reading {j : Fin k → Fin n} (hj : Function.Injective j) : f j=prefixMass hk F y := by
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair j (Fin.castLE hk) hj (Fin.castLE_injective hk)
    dsimp only [f,prefixMass];rw [← Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl A))]
    apply Finset.sum_congr rfl;intro x _
    have comp : Equiv.arrowCongr σ.symm (Equiv.refl A) x = x ∘ σ := by funext t; simp
    rw [comp,hsym];simp only [funext_iff,Function.comp_apply,hσ]
  have size : inj.card = n.descFactorial k := by
    dsimp only [inj];rw [← Fintype.card_subtype,Fintype.card_congr
      (Equiv.subtypeInjectiveEquivEmbedding _ _),Fintype.card_embedding_eq];simp
  have sub : (∑ j ∈ inj, f j) ≤ ∑ j, f j := by
    apply Finset.sum_le_univ_sum_of_nonneg;intro j;exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (h₀ x) (by split_ifs <;> norm_num)
  rw [Finset.sum_congr rfl (fun j hj => reading ((Finset.mem_filter.mp hj).2)),
    Finset.sum_const,size,nsmul_eq_mul,total] at sub
  dsimp only [distinctFraction];rw [div_mul_eq_mul_div];exact (div_le_iff₀ hN).mpr sub

private lemma tv_of_minorant {S : Type*} [Fintype S] (U V : S → ℝ) {r : ℝ}
    (hr : r ≤ 1) (hn : ∀ x, 0 ≤ U x)
    (hU : ∑ x, U x = 1) (hV : ∑ x, V x = 1) (hm : ∀ x, r * U x ≤ V x) :
    tvDist U V ≤ 1-r := by
  have hpt (x : S) :
      |U x - V x| ≤ (1-r)*U x + (V x-r*U x) := by
    have h₁ := mul_nonneg (sub_nonneg.mpr hr) (hn x)
    have h₂ := hm x
    apply abs_le.mpr
    constructor <;> nlinarith only [h₁, h₂]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpt x)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hU, hV, mul_one] at h
  rw [tvDist_eq_sum_abs_sub_div_two]
  linarith only [h]

private lemma pmf_total {S : Type*} [Fintype S] (p : PMF S) :
    ∑ x, (p x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x)]
  have h : ∑ x, p x = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [h, ENNReal.toReal_one]

private lemma iid_distinct_le [Nonempty A] (q : PMF A) (k : ℕ) :
    (∑ y ∈ Finset.univ.filter (fun y : Fin k → A => Function.Injective y),
        ∏ i, (q (y i)).toReal) ≤ distinctFraction (Fintype.card A) k := by
  classical
  let u := PMF.uniformFintype A
  have hu : u.iidDistinctProbability k ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    rw [← u.iidDistinctProbability_add_iidRepeatProbability k]
    exact le_self_add
  have h := (PMF.iidRepeatProbability_uniform_minimizes A q k).1
  have he := PMF.iidDistinctProbability_uniformFintype A k
  have hf : ((Fintype.card A).descFactorial k : ℝ≥0∞) /
      (Fintype.card A : ℝ≥0∞)^k ≠ ⊤ := he ▸ hu
  have hr := ENNReal.toReal_mono hf h
  rw [PMF.iidDistinctProbability_eq_sum,
    ENNReal.toReal_sum (fun y _ => ENNReal.prod_ne_top fun i _ => q.apply_ne_top (y i))]
    at hr
  simp only [ENNReal.toReal_prod, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_natCast] at hr
  refine le_trans ?_ hr
  apply le_of_eq; apply Finset.sum_congr ?_ (fun _ _ => rfl)
  ext z; simp

-- An event supplies a lower bound on the half-L¹ distance. In the
-- application the separating event is “every output letter is distinct”.
private lemma event_le_tv {S : Type*} [Fintype S] (B : S → Prop) [DecidablePred B]
    (U V : S → ℝ) (hU : ∑ x, U x = 1) (hV : ∑ x, V x = 1) :
    (∑ x ∈ Finset.univ.filter B, U x) - (∑ x ∈ Finset.univ.filter B, V x)
      ≤ tvDist U V := by
  classical
  have hpt (x : S) :
      2*(if B x then U x - V x else 0) - (U x - V x) ≤ |U x - V x| := by
    by_cases hx : B x
    · simp only [ite_eq_left hx]
      linarith only [le_abs_self (U x-V x)]
    · simp only [ite_eq_right hx, mul_zero, zero_sub]
      exact neg_le_abs _
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpt x)
  have he : (∑ x, if B x then U x - V x else 0) =
      (∑ x ∈ Finset.univ.filter B, U x) - ∑ x ∈ Finset.univ.filter B, V x := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, he, hU, hV, sub_self, sub_zero] at h
  rw [tvDist_eq_sum_abs_sub_div_two]
  linarith only [h]

open scoped Classical in
private theorem bounds [Nonempty A] {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) (F : (Fin n → A) → ℝ)
    (h₀ : ∀ x, 0 ≤ F x) (h₁ : ∑ x, F x = 1)
    (hsym : ∀ x (σ : Equiv.Perm (Fin n)), F (x ∘ σ) = F x) :
    let R := prefixMass hk F
    let M := productMix (k := k) F (fun x => empirical (seqType x))
    let ρ := distinctFraction n k
    (∀ y, ρ * R y ≤ M y) ∧ tvDist R M ≤ 1-ρ ∧
    (Fintype.card A = n →
      (∑ y ∈ Finset.univ.filter (fun y : Fin k → A => Function.Injective y), R y) = 1 →
      ∀ (m : ℕ) (π : PMF (Fin m)) (q : Fin m → PMF A),
        1-ρ ≤ tvDist R (productMix (fun j => (π j).toReal)
          (fun j a => (q j a).toReal))) := by
  classical
  let R := prefixMass hk F
  let M := productMix (k := k) F (fun x => empirical (seqType x))
  let ρ := distinctFraction n k
  have hR : ∑ y, R y = 1 := prefix_total hk F h₁
  have hM : ∑ y, M y = 1 :=
    mix_total k F _ h₁ (fun x => sum_empirical hn.ne' (seqType x))
  have hR₀ (y) : 0 ≤ R y := Finset.sum_nonneg fun x _ =>
    mul_nonneg (h₀ x) (by split_ifs <;> norm_num)
  have hρ : ρ ≤ 1 := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    apply (div_le_one (pow_pos hn' k)).2
    exact_mod_cast Nat.descFactorial_le_pow n k
  have hminor (y) : ρ * R y ≤ M y := minorize hn hk F h₀ hsym y
  refine ⟨hminor, tv_of_minorant R M hρ hR₀ hR hM hminor, ?_⟩
  intro hcard hdistinct m π q
  let V := productMix (k := k) (fun j => (π j).toReal) (fun j a => (q j a).toReal)
  let D := Finset.univ.filter (fun y : Fin k → A => Function.Injective y)
  have hV : ∑ y, V y = 1 :=
    mix_total k _ _ (pmf_total π) (fun j => pmf_total (q j))
  have hD : ∑ y ∈ D, V y ≤ ρ := by
    calc
      _ = ∑ j, (π j).toReal * ∑ y ∈ D, ∏ i, (q j (y i)).toReal := by
        dsimp only [V, productMix]
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ j, (π j).toReal * ρ := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        simpa only [D, ρ, hcard] using iid_distinct_le (q j) k
      _ = ρ := by rw [← Finset.sum_mul, pmf_total, one_mul]
  have h := event_le_tv (fun y : Fin k → A => Function.Injective y) R V hR hV
  change (∑ y ∈ D, R y) - (∑ y ∈ D, V y) ≤ tvDist R V at h
  change (∑ y ∈ D, R y) = 1 at hdistinct
  change 1-ρ ≤ tvDist R V
  linarith only [h, hdistinct, hD]

open scoped Classical in
/-- **The empirical iid mixture approximates an exchangeable prefix, sharply for distinct letters.**
For a normalized,
permutation-invariant mass on length-$n$ words, approximate its first $k$
letters by a mixture: select a word with its original mass, then independently
resample its letters $k$ times. At each atom the mixture dominates the prefix
mass multiplied by the collision-free fraction $\rho=(n)_k/n^k$. Its total
variation error is at most $1-\rho$. If the alphabet has $n$ symbols and the
prefix has distinct letters almost surely, no finite iid mixture has smaller
error than $1-\rho$.

Sources: P. Diaconis and D. Freedman, *Finite exchangeable sequences*, Ann. Probab. 8(4) (1980),
745–764, Theorem 13 (not read; unverified), for the total variation bound $1-\rho$ with the
empirical mixture. Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author
edition of August 16, 2024, note following Exercise I.52(d), p. 187, relates a finite iid-mixture
approximation to sampling with and without replacement; see also I.50(a), p. 186. The matching
lower bound against all finite iid mixtures in the distinct-letter case is credited to Diaconis
and Freedman (1980), Proposition 31 (not read; unverified), combined with the value $1-\rho$ of
the total variation distance between sampling with and without replacement in Exercise I.50(a).
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exchangeable_empirical_iid_mixture [Nonempty A] {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) (F : (Fin n → A) → ℝ)
    (h₀ : ∀ x, 0 ≤ F x) (h₁ : ∑ x, F x = 1)
    (hsym : ∀ x (σ : Equiv.Perm (Fin n)), F (x ∘ σ) = F x) :
    let R := fun y : Fin k → A => ∑ x, F x * (if ∀ i, x (Fin.castLE hk i) = y i then 1 else 0)
    let M := fun y : Fin k → A => ∑ x, F x * ∏ i, empirical (seqType x) (y i)
    let ρ := (n.descFactorial k : ℝ) / (n : ℝ)^k
    (∀ y, ρ * R y ≤ M y) ∧ tvDist R M ≤ 1-ρ ∧
      (Fintype.card A = n →
        (∑ y ∈ Finset.univ.filter (fun y : Fin k → A => Function.Injective y), R y) = 1 →
        ∀ (m : ℕ) (π : PMF (Fin m)) (q : Fin m → PMF A),
          1-ρ ≤ tvDist R (fun y => ∑ j, (π j).toReal * ∏ i, (q j (y i)).toReal)) :=
  bounds hn hk F h₀ h₁ hsym

end
end InformationTheory

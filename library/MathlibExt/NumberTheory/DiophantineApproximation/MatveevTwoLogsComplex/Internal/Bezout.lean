/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.Flat
import Mathlib.Tactic.Lemma

/-!
# A Bézout bound with jets

A Bézout bound for jets under the hypotheses of `Bez.affine_jets`, including `e ≤ 1` and a
derivation nonvanishing at the selected points when `n > 1`.
-/

namespace MatveevTwoLogsComplex.Internal
open LinearMap RingTheory.Sequence Ideal CategoryTheory Abelian Limits Pointwise
open IsSMulRegular ModuleCat

variable {k R : Type} [Field k] [Infinite k] [CommRing R] [IsNoetherianRing R] [Algebra k R]

private lemma choose_regular (V : Submodule k R) {I : Ideal R} (hV : Ideal.span (V : Set R) = I)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : ∃ r ∈ I, IsSMulRegular M r) : ∃ r ∈ V, IsSMulRegular M r := by
  classical
  obtain ⟨r, hr, hreg⟩ := h
  have hnot : r ∉ ⋃ p ∈ associatedPrimes R M, (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_compl_regular]
    exact not_not.mpr hreg
  have : Finite (associatedPrimes R M) := (associatedPrimes.finite R M).to_subtype
  let P (p : associatedPrimes R M) := (p.val.restrictScalars k).comap V.subtype
  have hp (p : associatedPrimes R M) : P p ≠ ⊤ := by
    intro he
    have hi : I ≤ p.val := by
      rw [← hV, Ideal.span_le]
      intro x hx
      have hm : (⟨x, hx⟩ : V) ∈ P p := by rw [he]; trivial
      exact hm
    exact hnot (Set.mem_iUnion₂.mpr ⟨p.val, p.property, hi hr⟩)
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hp
  use x.val, x.property
  by_contra hbad
  have hb : x.val ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_compl_regular]
    exact hbad
  obtain ⟨p, hp', he⟩ := Set.mem_iUnion₂.mp hb
  exact hx ⟨p, hp'⟩ he

omit [Infinite k] [IsNoetherianRing R] in
open Module in
private lemma step_rank {M N : Type} [AddCommGroup M] [Module k M] [Module R M]
    [IsScalarTower k R M] [AddCommGroup N] [Module k N]
    {r : R} (hr : IsSMulRegular M r) (q : M →ₗ[k] N) (hq : ∀ m, q (r • m) = 0)
    (U W : Submodule k M) [Module.Finite k W] (h : ∀ m ∈ U, r • m ∈ W) :
    finrank k (W.map q) + finrank k U ≤ finrank k W := by
  let f := q.domRestrict W
  let g : U →ₗ[k] W := (((lsmul R M r).restrictScalars k).domRestrict U).codRestrict W
    (fun m => h m.val m.property)
  have hg (m : U) : g m ∈ ker f := hq m.val
  have hi : Function.Injective (g.codRestrict (ker f) hg) := by
    intro x y he
    exact Subtype.ext (hr (congrArg (fun w : ker f => (w.val : M)) he))
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [← range_domRestrict]
  exact (Nat.add_le_add_left hle _).trans (le_of_eq f.finrank_range_add_finrank_ker)

open Module in
-- Filtered affine Bézout bound. Take N = R/I, W a space of interpolation
-- witnesses for the finite jets, and F j the polynomials with j extra degree blocks.
private theorem filtered_bound (V : Submodule k R) {I : Ideal R} (hV : Ideal.span (V : Set R) = I)
    (N : ModuleCat.{0} R) [Module.Finite R N] (hN : Module.annihilator R N = I)
    (d : ℕ) (M : ModuleCat.{0} R) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    (hext : ∀ i < d, Subsingleton (Ext N M i))
    (F : ℕ → Submodule k M) (hfin : ∀ j, Module.Finite k (F j))
    (hF : ∀ j r, r ∈ V → ∀ m ∈ F j, r • m ∈ F (j + 1))
    (W : Submodule k M) (hw : ∀ j, W ≤ F j)
    (hind : ∀ w ∈ W, w ∈ I • (⊤ : Submodule R M) → w = 0) (j : ℕ) :
    finrank k W * (j+d).choose d ≤ finrank k (F j) := by
  induction d generalizing M j with
  | zero => simpa using Submodule.finrank_mono (hw j)
  | succ d ih =>
    have : Subsingleton (N ⟶ M) := Ext.addEquiv₀.subsingleton_congr.mp (hext 0 (by omega))
    have : Subsingleton (N →ₗ[R] M) := ModuleCat.homAddEquiv.symm.subsingleton
    obtain ⟨r, hr, reg⟩ := choose_regular V hV M (by
      rw [← hN]; exact subsingleton_linearMap_iff.mp this)
    have hrI : r ∈ I := hV ▸ Ideal.subset_span hr
    have he' : ∀ i < d, Subsingleton (Ext N ↧(QuotSMulTop r M) i) := by
      intro i hi
      have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext i (by omega))
      have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext (i + 1) (by omega))
      exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
        ((Ext.covariant_sequence_exact₃' N reg.smulShortComplex_shortExact) i (i + 1) rfl)
        (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
    let p := r • (⊤ : Submodule R M)
    let q := p.mkQ.restrictScalars k
    have hpre : Submodule.comap p.mkQ (I • (⊤ : Submodule R (QuotSMulTop r M))) =
        I • (⊤ : Submodule R M) := by
      rw [Submodule.comap_smul_top_of_surjective I _ p.mkQ_surjective, Submodule.ker_mkQ,
        sup_eq_left]
      unfold p
      rw [← Submodule.ideal_span_singleton_smul]
      exact Submodule.smul_mono_left ((Ideal.span_singleton_le_iff_mem I).mpr hrI)
    have hi : ∀ w ∈ W, q w ∈ I • (⊤ : Submodule R (QuotSMulTop r M)) → w = 0 := by
      intro w hw' h
      exact hind w hw' (hpre ▸ (show w ∈ Submodule.comap p.mkQ
        (I • (⊤ : Submodule R (QuotSMulTop r M))) from h))
    have hinj : Function.Injective (q.domRestrict W) := by
      rw [injective_iff_map_eq_zero]
      intro w he
      refine Subtype.ext (hi w w.property ?_)
      change q w.val = 0 at he
      rw [he]; exact zero_mem _
    have rank_eq : finrank k (W.map q) = finrank k W := by
      rw [← range_domRestrict]; exact finrank_range_of_inj hinj
    have ih' : ∀ t, finrank k W * (t+d).choose d ≤ finrank k ((F t).map q) := by
      intro t
      rw [← rank_eq]
      refine ih ↧(QuotSMulTop r M) he' (fun a => (F a).map q) (fun _ => inferInstance)
        ?_ (W.map q) (fun a => Submodule.map_mono (hw a)) ?_ t
      · rintro a x hx _ ⟨m, hm, rfl⟩
        exact ⟨x • m, hF a x hx m hm, map_smul p.mkQ x m⟩
      · rintro _ ⟨w, h, rfl⟩ hm
        rw [hi w h hm, map_zero]
    induction j with
    | zero => simpa using Submodule.finrank_mono (hw 0)
    | succ j hj =>
      have q0 (m : M) : q (r • m) = 0 := by
        exact (Submodule.Quotient.mk_eq_zero _).mpr
          ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨m, trivial, rfl⟩)
      have ht := step_rank reg q q0 (F j) (F (j + 1)) (hF j r hr)
      rw [show (j + 1 + (d + 1)).choose (d+1) = (j+1+d).choose d +
            (j+(d+1)).choose (d+1) from by
            rw [show j + (d+1) = j+1+d by omega]
            exact Nat.choose_succ_succ (j+1+d) d, Nat.mul_add]
      exact (Nat.add_le_add (ih' (j + 1)) hj).trans ht

private lemma remove_shift {a b d c : ℕ} (h : ∀ j : ℕ, a * j ^ d ≤ b * (j+c) ^ d) :
    a ≤ b := by
  by_contra! hlt
  let j := a * c * d + 1
  have aux (l : ℕ) : (j+c)^l * j ≤ j^l * j + c*l*(j+c)^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hi := Nat.mul_le_mul_right (j+c) ih
      have hj := Nat.mul_le_mul_left (c*j) (Nat.pow_le_pow_left (Nat.le_add_right j c) l)
      have hk := Nat.mul_le_mul_left ((j+c)^l*c) (Nat.le_add_right j c)
      simp only [pow_succ]
      nlinarith only [hi, hj, hk]
  have hj : 0 < (j+c)^d := Nat.pow_pos (by unfold j; omega)
  have h1 := Nat.mul_le_mul_left a (aux d)
  have h2 := Nat.mul_le_mul_right j (h j)
  have h3 := Nat.mul_le_mul_right ((j+c)^d*j) (Nat.succ_le_of_lt hlt)
  have h4 : (a*c*d)*((j+c)^d) < j*((j+c)^d) := Nat.mul_lt_mul_of_pos_right (by omega) hj
  nlinarith only [h1, h2, h3, h4]

-- A bidegree filtration: m additive coordinates, optionally one multiplicative coordinate.
-- The factor `m+1` in the mixed case matters in the application.
private lemma block_count {a m e T S c : ℕ} (he : e ≤ 1) (ht : 0 < T) (hs : 0 < S)
    (h : ∀ j : ℕ, a * (j + (m + e)).choose (m + e) ≤
      (j*T + c + m).choose m * (j*S + c + 1)^e) : a ≤ (m+1)^e * T^m * S^e := by
  refine remove_shift (c := c + m + 1) (d := m + e) ?_
  intro j
  let b := j + (c + m + 1)
  have ha : j^(m + e) ≤ (m + e).factorial * (j+(m + e)).choose (m + e) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_sub_le_descFactorial _ _)
  have hb : m.factorial * (j*T+c+m).choose m ≤ (T*b)^m := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    refine (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _)
    unfold b
    nlinarith
  have hc : (j*S+c+1)^e ≤ (S*b)^e := by
    refine Nat.pow_le_pow_left ?_ _
    unfold b
    nlinarith
  have hd : (m + e).factorial = m.factorial * (m+1)^e := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl <;>
      simp [Nat.factorial_succ, Nat.mul_comm]
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos m)
  calc
    _ ≤ m.factorial * (a * ((m + e).factorial * (j+(m + e)).choose (m + e))) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha)
    _ = m.factorial * ((m + e).factorial * (a * (j+(m + e)).choose (m + e))) := by ring
    _ ≤ m.factorial * ((m + e).factorial * ((j*T+c+m).choose m * (j*S+c+1)^e)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h j))
    _ = (m + e).factorial * ((m.factorial * (j*T+c+m).choose m) * (j*S+c+1)^e) := by ring
    _ ≤ (m + e).factorial * ((T*b)^m * (S*b)^e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hc)
    _ = _ := by rw [hd, mul_pow, mul_pow S b]; unfold b; ring

open Module in
-- Bézout in a possibly localized coordinate ring. `V` is the span of equations,
-- `rs` (not degree bounded) can be univariate monics from the Nullstellensatz.
private theorem jet_bezout (V : Submodule k R) {I : Ideal R} (hV : Ideal.span (V : Set R) = I)
    (hI : I ≠ ⊤) {m e T S c : ℕ} (he : e ≤ 1) (ht : 0 < T) (hs : 0 < S)
    (rs : List R) (hlen : rs.length = m + e) (hmem : ∀ r ∈ rs, r ∈ I)
    (hreg : RingTheory.Sequence.IsRegular R rs)
    (F : ℕ → Submodule k R) (hfin : ∀ j, Module.Finite k (F j))
    (hsize : ∀ j : ℕ, finrank k (F j) ≤ (j*T+c+m).choose m * (j*S+c+1)^e)
    (hF : ∀ j r, r ∈ V → ∀ x ∈ F j, r * x ∈ F (j + 1))
    (W : Submodule k R) (hw : ∀ j, W ≤ F j) (hind : ∀ w ∈ W, w ∈ I → w = 0) :
    finrank k W ≤ (m+1)^e * T^m * S^e := by
  have eq : I • (⊤ : Submodule R R) = I := by
    change I * (⊤ : Ideal R) = I
    simp
  have hlt : I • (⊤ : Submodule R R) < ⊤ := eq.symm ▸ hI.lt_top
  have ann : Module.annihilator R (R ⧸ I) = I := Ideal.annihilator_quotient
  have hsupp : Module.support R (R ⧸ I) ⊆ PrimeSpectrum.zeroLocus I := by
    rw [Module.support_eq_zeroLocus, ann]
  have hext := ModuleCat.subsingleton_ext_of_exists_isRegular I ↧(R ⧸ I) hsupp
    ↧R hlt rs hmem hreg
  rw [hlen] at hext
  refine block_count he ht hs fun j => le_trans ?_ (hsize j)
  exact filtered_bound V hV ↧(R ⧸ I) ann (m + e) ↧R hext F hfin hF W hw (by rw [eq]; exact hind) j

end MatveevTwoLogsComplex.Internal

namespace MatveevTwoLogsComplex.Internal.Bez
open MvPolynomial RingTheory.Sequence
variable {σ : Type}
/-- Polynomials over `ℂ` in the variables `σ`. -/
public abbrev A (σ : Type) := MvPolynomial σ ℂ

-- Evaluation at the hyperplane `X i = c`.
private noncomputable def cut (i : σ) (c : ℂ) : A σ →ₐ[ℂ] A σ := by
  classical
  exact aeval (fun j => if j = i then C c else X j)

@[simp] private lemma cut_x (i : σ) (c : ℂ) : cut i c (X i) = C c := by simp [cut]
@[simp] private lemma cut_c (i : σ) (c d : ℂ) : cut i c (C d) = C d := by simp [cut]
@[simp] private lemma cut_y {i j : σ} (c : ℂ) (h : j ≠ i) : cut i c (X j) = X j := by simp [cut,h]

private lemma cut_dvd (i : σ) (c : ℂ) (f : A σ) : X i - C c ∣ f - cut i c f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]; exact dvd_add hf hg
  | mul_X f j hf =>
    rw [map_mul, show f * X j - cut i c f * cut i c (X j) =
      (f - cut i c f) * X j + cut i c f * (X j - cut i c (X j)) by ring]
    refine dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right ?_ _)
    by_cases h : j = i <;> simp [h]

-- Cancel a linear factor in a fresh variable modulo an ideal whose generators
-- are fixed by the corresponding hyperplane projection.
private lemma fresh (i : σ) (c : ℂ) (S : Set (A σ)) (hS : ∀ f ∈ S, cut i c f = f) :
    IsSMulRegular (A σ ⧸ Ideal.span S) (X i - C c) := by
  let I := Ideal.span S
  let z : A σ := X i - C c
  have h (f : A σ) (hf : f ∈ I) : ∃ q ∈ I, f - cut i c f = z * q := by
    induction hf using Submodule.span_induction with
    | mem f hf => exact ⟨0, I.zero_mem, by simp [hS f hf]⟩
    | zero => exact ⟨0, I.zero_mem, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨q,hq,he⟩ := hf
      obtain ⟨r,hr,he'⟩ := hg
      exact ⟨q+r, I.add_mem hq hr, by rw [map_add,add_sub_add_comm,he,he',mul_add]⟩
    | smul a f hf ih =>
      obtain ⟨q,hq,he⟩ := ih
      obtain ⟨b,hb⟩ := cut_dvd i c a
      refine ⟨b*f + cut i c a*q, I.add_mem (I.mul_mem_left _ hf) (I.mul_mem_left _ hq), ?_⟩
      rw [smul_eq_mul,map_mul]
      change a - cut i c a = z * b at hb
      linear_combination f * hb + cut i c a * he
  have hz : z ≠ 0 := by
    intro he
    have hh := congrArg (eval (fun _ => c + 1)) he
    simp [z] at hh
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro x
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk I (z*r) = 0 → Ideal.Quotient.mk I r = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
  intro hr
  obtain ⟨q,hq,he⟩ := h (z*r) hr
  have hz' : cut i c z = 0 := by simp [z]
  rw [map_mul, hz', zero_mul, sub_zero] at he
  rwa [mul_left_cancel₀ hz he]

private noncomputable def annih (Z : Finset (σ → ℂ)) (i : σ) : A σ :=
  ∏ z ∈ Z, (X i - C (z i))

private lemma reg_anni (Z : Finset (σ → ℂ)) (i : σ) (S : Set (A σ))
    (hS : ∀ c f, f ∈ S → cut i c f = f) : IsSMulRegular (A σ ⧸ Ideal.span S) (annih Z i) := by
  classical
  unfold annih
  induction Z using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, IsSMulRegular.one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (fresh i (a i) S (hS _)).mul ih

private lemma reg_seq (Z : Finset (σ → ℂ)) (k : σ → ℕ) {l : List σ} (hl : l.Nodup) :
    IsWeaklyRegular (A σ) (l.map fun i => annih Z i ^ k i) := by
  classical
  constructor
  intro i hi
  let r := fun j => annih Z j ^ k j
  have hi' : i < l.length := by simpa using hi
  have top (I : Ideal (A σ)) : (I • (⊤ : Submodule (A σ) (A σ))) = I := by
    change I * (⊤ : Ideal (A σ)) = I
    simp
  rw [top, List.getElem_map, ← List.map_take]
  refine IsSMulRegular.pow _ (reg_anni Z l[i] {f | f ∈ (l.take i).map r} ?_)
  intro c f hf
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  have hji : j ≠ l[i] := by
    obtain ⟨b,hb,hbi⟩ := List.mem_iff_getElem.mp hj
    have hb' : b < i := by simp at hb; omega
    rw [List.getElem_take] at hbi
    intro he
    have heq : (⟨b,by omega⟩ : Fin l.length) = ⟨i,hi'⟩ := hl.injective_get (hbi.trans he)
    have : b = i := congrArg Fin.val heq
    omega
  simp [r, annih, map_prod, hji]

variable [Fintype σ]

-- A finite zero set on D(u) gives a full regular sequence in the localized ideal.
-- Multiplying by u before applying the Nullstellensatz takes care of *all* boundary zeros.
private lemma exists_sequence {R : Type} [CommRing R] [Algebra (A σ) R] {u : A σ}
    [IsLocalization.Away u R] (I : Ideal R) (hI : I ≠ ⊤)
    (hfin : {z | z ∈ zeroLocus ℂ (I.comap (algebraMap (A σ) R)) ∧ eval z u ≠ 0}.Finite) :
    ∃ rs : List R, rs.length = Fintype.card σ ∧ (∀ r ∈ rs, r ∈ I) ∧ IsRegular R rs := by
  classical
  let Z := hfin.toFinset
  let f := algebraMap (A σ) R
  have hu : IsUnit (f u) :=
    IsLocalization.map_units R (⟨u, Submonoid.mem_powers u⟩ : Submonoid.powers u)
  have aux (i : σ) : ∃ k : ℕ, f (annih Z i ^ k) ∈ I := by
    have hm : u * annih Z i ∈ vanishingIdeal ℂ (zeroLocus ℂ (I.comap f)) := by
      rw [mem_vanishingIdeal_iff]
      intro z hz
      rw [aeval_eq_eval, map_mul]
      by_cases he : eval z u = 0
      · exact mul_eq_zero_of_left he _
      have hZ : z ∈ Z := hfin.mem_toFinset.mpr ⟨hz,he⟩
      apply mul_eq_zero_of_right
      rw [annih, map_prod]
      exact Finset.prod_eq_zero hZ (by simp)
    rw [vanishingIdeal_zeroLocus_eq_radical, Ideal.mem_radical_iff] at hm
    obtain ⟨k,hk⟩ := hm
    refine ⟨k, ?_⟩
    change f ((u * annih Z i)^k) ∈ I at hk
    rw [mul_pow, map_mul, map_pow f u] at hk
    obtain ⟨w,hw⟩ := (hu.pow k).exists_left_inv
    simpa only [← mul_assoc,hw,one_mul] using I.mul_mem_left w hk
  choose k hk using aux
  let r := fun i => annih Z i ^ k i
  let l := (Finset.univ : Finset σ).toList
  have hl : l.Nodup := Finset.nodup_toList _
  let rs := (l.map r).map f
  have hmem : ∀ y ∈ rs, y ∈ I := by
    intro y hy
    obtain ⟨_,ht,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact hk i
  refine ⟨rs, by simp [rs,l], hmem, (reg_seq Z k hl).of_isLocalization R (Submonoid.powers u), ?_⟩
  change (⊤ : Ideal R) ≠ Ideal.ofList rs * ⊤
  rw [Ideal.mul_top]
  exact ne_of_gt ((Ideal.span_le.mpr (show {r | r ∈ rs} ⊆ I from fun _ h => hmem _ h)).trans_lt
    hI.lt_top)

end MatveevTwoLogsComplex.Internal.Bez

namespace MatveevTwoLogsComplex.Internal.Bez
open MvPolynomial Finset
noncomputable section

/-- `k` additive variables and `e` multiplicative ones. -/
public abbrev Vars (k e : ℕ) := Fin k ⊕ Fin e
/-- Exponent vectors in `Vars k e`. -/
public abbrev Deg (k e : ℕ) := Vars k e → ℕ
variable {k e : ℕ}

/-- Total degree at most `t` in the additive variables and degree at most `s` in each other one. -/
@[expose] public def fits (t s : ℕ) (d : Deg k e) : Prop :=
  (∑ i, d (.inl i)) ≤ t ∧ ∀ j, d (.inr j) ≤ s

private def pad {t s : ℕ} (d : {d : Deg k e // fits t s d}) :
    (univ : Finset (Option (Fin k))).finsuppAntidiag t × (Fin e → Fin (s+1)) := by
  let a : Option (Fin k) → ℕ := fun i => match i with
    | none => t - ∑ i, d.1 (.inl i)
    | some i => d.1 (.inl i)
  refine (⟨Finsupp.equivFunOnFinite.symm a, ?_⟩,
    fun j => ⟨d.1 (.inr j), Nat.lt_succ_of_le (d.2.2 j)⟩)
  rw [mem_finsuppAntidiag]
  refine ⟨?_,subset_univ _⟩
  simpa [a,Fintype.sum_option] using Nat.sub_add_cancel d.2.1

private theorem pad_inj {t s : ℕ} :
    Function.Injective (pad (k := k) (e := e) (t := t) (s := s)) := by
  intro a b h
  ext i
  cases i with
  | inl i => exact congrArg (fun r => r.1.val (some i)) h
  | inr j => exact congrArg (fun r => (r.2 j).val) h

private instance instFiniteFits (t s : ℕ) : Finite {d : Deg k e // fits t s d} :=
  Finite.of_injective pad pad_inj

private lemma count (t s : ℕ) :
    Nat.card {d : Deg k e // fits t s d} ≤ (t+k).choose k * (s+1)^e := by
  have h := Nat.card_le_card_of_injective _ (pad_inj (k := k) (e := e) (t := t) (s := s))
  refine h.trans (le_of_eq ?_)
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_finsuppAntidiag_nat_eq_choose, card_univ,Fintype.card_option,Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show k+1+t-1 = t+k by omega]
  rw [← Nat.choose_symm (show t ≤ t+k by omega),Nat.add_sub_cancel_left]

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- The monomial with exponents `d` in the elements `w`. -/
@[expose] public def mono (w : Vars k e → R) (d : Deg k e) : R := ∏ i, w i ^ d i

/-- The span of the monomials whose exponents fit `t` and `s`. -/
@[expose] public def block (w : Vars k e → R) (t s : ℕ) : Submodule ℂ R :=
  Submodule.span ℂ (Set.range (fun d : {d : Deg k e // fits t s d} => mono w d.val))

private instance block_finite (w : Vars k e → R) (t s : ℕ) : Module.Finite ℂ (block w t s) :=
  Module.Finite.span_of_finite ℂ (Set.finite_range _)

private lemma block_rank (w : Vars k e → R) (t s : ℕ) : Module.finrank ℂ (block w t s) ≤
    (t+k).choose k * (s+1)^e := by
  apply le_trans _ (count (k := k) (e := e) t s)
  let := Fintype.ofFinite {d : Deg k e // fits t s d}
  rw [Nat.card_eq_fintype_card]
  exact finrank_range_le_card _

/-- The product of elements of two blocks lies in the block of the summed bounds. -/
public lemma block_mul (w : Vars k e → R) {t s t' s' : ℕ} {x y : R}
    (hx : x ∈ block w t s) (hy : y ∈ block w t' s') : x*y ∈ block w (t+t') (s+s') := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add => rw [add_mul]; exact Submodule.add_mem _ (by assumption) (by assumption)
  | smul => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (by assumption)
  | mem x hx =>
    obtain ⟨d,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add => rw [mul_add]; exact Submodule.add_mem _ (by assumption) (by assumption)
    | smul => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ (by assumption)
    | mem y hy =>
      obtain ⟨d',rfl⟩ := hy
      apply Submodule.subset_span
      have h : fits (t+t') (s+s') (d.1+d'.1) := by
        simp only [fits,Pi.add_apply,sum_add_distrib]
        exact ⟨Nat.add_le_add d.2.1 d'.2.1, fun j => Nat.add_le_add (d.2.2 j) (d'.2.2 j)⟩
      exact ⟨⟨_, h⟩, by simp [mono, pow_add, prod_mul_distrib]⟩

/-- Blocks increase with their bounds. -/
public lemma block_mono (w : Vars k e → R) {t s t' s' : ℕ} (ht : t ≤ t') (hs : s ≤ s') :
    block w t s ≤ block w t' s' := by
  apply Submodule.span_mono
  rintro _ ⟨d,rfl⟩
  exact ⟨⟨d.1,d.2.1.trans ht,fun j => (d.2.2 j).trans hs⟩,rfl⟩

private lemma poly_block (Q : A (Vars k e)) {t s : ℕ}
    (h : ∀ d ∈ Q.support, fits t s (k := k) (e := e) d) :
    Q ∈ block X t s := by
  rw [Q.as_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d,h d hd⟩,rfl⟩)

private lemma exists_block (Q : A (Vars k e)) : ∃ c, Q ∈ block X c c := by
  let w (d : Vars k e →₀ ℕ) := ∑ i, d i
  refine ⟨Q.support.sup w, poly_block Q ?_⟩
  intro d hd
  have hu := Finset.le_sup (f := w) hd
  unfold w at hu
  refine ⟨?_,fun j => le_trans (single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _)
    (mem_univ (Sum.inr j : Vars k e))) hu⟩
  rw [Fintype.sum_sum_type] at hu
  exact le_trans (Nat.le_add_right _ _) hu

variable {N : Type} [AddCommGroup N] [Module ℂ N] [Module.Finite ℂ N]

private lemma range_in_block (r : N →ₗ[ℂ] A (Vars k e)) : ∃ c, LinearMap.range r ≤ block X c c := by
  classical
  let b := Module.finBasis ℂ N
  choose t ht using (fun i => exists_block (r (b i)))
  refine ⟨univ.sup t, ?_⟩
  rintro _ ⟨x,rfl⟩
  rw [← b.sum_repr x, map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul]
  exact Submodule.smul_mem _ _ (block_mono _ (le_sup hi) (le_sup hi) (ht i))

-- The quantitative localized affine bound with a rank witness in the original
-- polynomial ring. No hypothesis of a regular sequence or a filtration is necessary.
private theorem affine_bound [IsNoetherianRing R] [Algebra (A (Vars k e)) R]
    [IsScalarTower ℂ (A (Vars k e)) R] {u : A (Vars k e)} [IsLocalization.Away u R]
    {T S : ℕ} (he : e ≤ 1) (hT : 0 < T) (hS : 0 < S)
    (V : Submodule ℂ (A (Vars k e))) (hV : V ≤ block X T S)
    (I : Ideal R) (hI : I ≠ ⊤)
    (hi : Ideal.span (algebraMap (A (Vars k e)) R '' (V : Set _)) = I)
    (hfin : {z | z ∈ zeroLocus ℂ (I.comap (algebraMap (A (Vars k e)) R)) ∧ eval z u ≠ 0}.Finite)
    (L : A (Vars k e) →ₗ[ℂ] N) (hL : Function.Surjective L)
    (hk : ∀ q, algebraMap (A (Vars k e)) R q ∈ I → L q = 0) :
    Module.finrank ℂ N ≤ (k+1)^e * T^k * S^e := by
  classical
  let f := (IsScalarTower.toAlgHom ℂ (A (Vars k e)) R).toLinearMap
  obtain ⟨rs,hlen,hmem,hreg⟩ := exists_sequence (u := u) I hI hfin
  have hr : rs.length = k + e := by simpa [Vars] using hlen
  obtain ⟨r,er⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  have ele (x : N) : L (r x) = x := DFunLike.congr_fun er x
  obtain ⟨c,hc⟩ := range_in_block r
  let F (j : ℕ) := (block (X : Vars k e → A (Vars k e)) (j*T+c) (j*S+c)).map f
  have hf (j : ℕ) : Module.Finite ℂ (F j) := by unfold F; infer_instance
  have hsize (j : ℕ) : Module.finrank ℂ (F j) ≤ (j*T+c+k).choose k * (j*S+c+1)^e :=
    (Submodule.finrank_map_le _ _).trans (block_rank _ _ _)
  have hzero (x : N) (hx : (f.comp r) x ∈ I) : x = 0 := (ele x).symm.trans (hk (r x) hx)
  have inj : Function.Injective (f.comp r) := by
    rw [injective_iff_map_eq_zero]
    exact fun x hx => hzero x (hx.symm ▸ I.zero_mem)
  rw [← LinearMap.finrank_range_of_inj inj]
  refine jet_bezout (V.map f) hi hI he hT hS rs hr hmem hreg F hf hsize ?_ _ ?_ ?_
  · rintro j _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    refine ⟨a*b, ?_, map_mul (algebraMap (A (Vars k e)) R) a b⟩
    rw [show (j+1)*T+c = T+(j*T+c) by ring, show (j+1)*S+c = S+(j*S+c) by ring]
    exact block_mul _ (hV ha) hb
  · rintro j _ ⟨x,rfl⟩
    exact ⟨r x,block_mono _ (Nat.le_add_left _ _) (Nat.le_add_left _ _) (hc ⟨x,rfl⟩),rfl⟩
  · rintro _ ⟨x,rfl⟩ hh; rw [hzero x hh,map_zero]
end
end MatveevTwoLogsComplex.Internal.Bez

namespace MatveevTwoLogsComplex.Internal.Bez
open Finset
noncomputable section
variable {R : Type} [CommRing R] [Algebra ℂ R]
variable (D : Derivation ℂ R R) (x : R →ₐ[ℂ] ℂ)

/-- The linear form `f ↦ x (Dʲ f)`. -/
@[expose] public def functional (j : ℕ) : R →ₗ[ℂ] ℂ := x.toLinearMap.comp (D.toLinearMap ^ j)

@[simp] private lemma functional_zero (f : R) : functional D x 0 f = x f := by simp [functional]
private lemma functional_succ (j : ℕ) (f : R) :
    functional D x (j+1) f = functional D x j (D f) := by
  simp [functional,pow_succ]

/-- `functional D x j f = x (D^[j] f)`. -/
public lemma functional_iter (j : ℕ) (f : R) : functional D x j f = x (D^[j] f) := by
  exact congrArg x (pow_apply_eq_iterate (D.toLinearMap : Module.End ℂ R) j f)

-- The leading term in a product when the first j derivatives of f vanish.
private lemma functional_mul (j : ℕ) (f g : R) (h : ∀ a < j, functional D x a f = 0) :
    functional D x j (f*g) = functional D x j f * x g := by
  induction j generalizing f g with
  | zero => simp
  | succ j ih =>
    rw [functional_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
      ih f (D g) (fun a ha => h a (by omega)), h j (by omega), zero_mul, zero_add,
      mul_comm g, ih, functional_succ]
    intro a ha
    rw [← functional_succ]
    exact h _ (by omega)

-- Vanishing to order n is an ideal condition and it is saturated away from the point.
private lemma jet_span {n : ℕ} {S : Set R} (h : ∀ f ∈ S, ∀ a < n, functional D x a f = 0)
    (f : R) (hf : f ∈ Ideal.span S) : ∀ a < n, functional D x a f = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact h f hf
  | zero => simp
  | add f g _ _ hf hg => intro a ha; rw [map_add, hf a ha, hg a ha, add_zero]
  | smul b f _ hf =>
    intro a ha
    rw [smul_eq_mul, mul_comm, functional_mul D x a f b (fun j hj => hf j (hj.trans ha)),
      hf a ha, zero_mul]

private lemma jet_cancel {n : ℕ} (f g : R) (hg : x g ≠ 0)
    (h : ∀ a < n, functional D x a (f * g) = 0) : ∀ a < n, functional D x a f = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    have he := h a ha
    rw [functional_mul D x a f g (fun j hj => ih j hj (hj.trans ha))] at he
    exact (mul_eq_zero.mp he).resolve_right hg

private lemma jet_power (r f : R) (hr : x r = 0) (n a : ℕ) (ha : a ≤ n) :
    functional D x a (r^n*f) = if a = n then n.factorial * (x (D r))^n * x f else 0 := by
  induction n generalizing f a with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero ha; simp
  | succ n ih =>
    cases a with
    | zero => simp [hr]
    | succ a =>
      have he : D (r^(n+1)*f) = r^n * (r*D f + (n+1 : R)*D r*f) := by
        rw [Derivation.leibniz, D.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
          pow_succ]
        ring
      rw [functional_succ, he, ih _ a (by omega)]
      by_cases h : a = n
      · subst a; simp [hr, Nat.factorial_succ, pow_succ]; ring
      · simp [h]

variable {ι : Type} [Finite ι] (v : ι → R →ₐ[ℂ] ℂ)

open scoped Classical in
private lemma separators (hi : Function.Injective v) :
    ∃ p : ι → R, ∀ i j, v i (p j) = if i = j then 1 else 0 := by
  classical
  have := Fintype.ofFinite ι
  have aux (j i : ι) (hne : i ≠ j) : ∃ r, v j r = 1 ∧ v i r = 0 := by
    obtain ⟨a,ha⟩ : ∃ a, v j a ≠ v i a := by
      by_contra! he
      exact hne (hi (DFunLike.ext _ _ (fun a => (he a).symm)))
    refine ⟨(v j a - v i a)⁻¹ • (a - algebraMap ℂ R (v i a)), ?_, ?_⟩
    · simp [map_smul, sub_ne_zero.mpr ha]
    · simp
  choose! r hr using aux
  refine ⟨fun j => ∏ i ∈ univ.erase j, r j i, fun i j => ?_⟩
  rw [map_prod]
  by_cases h : i = j
  · subst i; rw [ite_eq_left rfl]; exact prod_eq_one fun a ha => (hr j a (mem_erase.mp ha).1).1
  · rw [ite_eq_right h]; exact prod_eq_zero (mem_erase.mpr ⟨h,mem_univ i⟩) (hr j i h).2

-- Univariate jet interpolation at a finite set of distinct points.
private lemma interpolate (hi : Function.Injective v) (n : ℕ)
    (hd : 1 < n → ∀ i, ∃ w, v i (D w) ≠ 0) (b : ι → ℕ → ℂ) :
    ∃ f, ∀ i, ∀ j < n, functional D (v i) j f = b i j := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨p,hp⟩ := separators v hi
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih (fun h => hd (by omega))
    have aux (i : ι) : ∃ r, (∀ j, v j r = 0) ∧ (v i (D r))^n ≠ 0 := by
      by_cases hn : n = 0
      · exact ⟨0,by simp,by simp [hn]⟩
      obtain ⟨w,hw⟩ := hd (by omega) i
      let t := w - algebraMap ℂ R (v i w)
      have ht : v i t = 0 := by simp [t]
      refine ⟨p i * t, ?_, pow_ne_zero n ?_⟩
      · intro j; by_cases he : j = i
        · subst j; simp [ht]
        · simp [hp, he]
      · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,ht,hp]
        simpa [t] using hw
    choose r hr using aux
    let a (i : ι) := (b i n - functional D (v i) n f) / (n.factorial * (v i (D (r i)))^n)
    refine ⟨f + ∑ i, r i ^ n * (a i • p i), ?_⟩
    intro j k hk
    rw [map_add,map_sum]
    have hjet (i : ι) := jet_power D (v j) (r i) (a i • p i) ((hr i).1 j) n k (by omega)
    simp_rw [hjet]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with he|he
    · simp [he.ne, hf j k he]
    · subst k
      rw [sum_eq_single j]
      · have hden : (n.factorial : ℂ) * (v j (D (r j)))^n ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (hr j).2
        simp only [ite_true,map_smul,hp,smul_eq_mul,mul_one,a]
        rw [mul_div_cancel₀ _ hden]; ring
      · intro i _ h; simp [hp,h.symm]
      · simp

end
end MatveevTwoLogsComplex.Internal.Bez

namespace MatveevTwoLogsComplex.Internal.Bez
open MvPolynomial
noncomputable section

variable {k e : ℕ}

private lemma span_eq (S : Set (A (Vars k e))) :
    Ideal.span (Submodule.span ℂ S : Set (A (Vars k e))) = Ideal.span S := by
  apply le_antisymm _ (Ideal.span_mono Submodule.subset_span)
  rw [Ideal.span_le]
  exact show Submodule.span ℂ S ≤ (Ideal.span S).restrictScalars ℂ from
    Submodule.span_le.mpr Ideal.subset_span

/-- A Bézout bound with jets: under the stated hypotheses, `|ι| n ≤ (k + 1)ᵉ Tᵏ Sᵉ`. -/
public theorem affine_jets {T S n : ℕ} (he : e ≤ 1) (hT : 0 < T) (hS : 0 < S)
    (u : A (Vars k e)) (E : Set (A (Vars k e)))
    (hb : ∀ q ∈ E, q ∈ block X T S)
    (hfin : {z | eval z u ≠ 0 ∧ ∀ q ∈ E, eval z q = 0}.Finite)
    (D : Derivation ℂ (A (Vars k e)) (A (Vars k e)))
    {ι : Type} [Fintype ι] (v : ι → Vars k e → ℂ) (hi : Function.Injective v)
    (hv : ∀ i, eval (v i) u ≠ 0)
    (hd : 1 < n → ∀ i, ∃ w, eval (v i) (D w) ≠ 0)
    (hj : ∀ i, ∀ q ∈ E, ∀ j < n, eval (v i) (D^[j] q) = 0) :
    Fintype.card ι * n ≤ (k+1)^e * T^k * S^e := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  let i₀ : ι := Classical.choice hι
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  have hu : u ≠ 0 := by intro h; apply hv i₀; simp [h]
  let R := Localization.Away u
  let f := algebraMap (A (Vars k e)) R
  let I := Ideal.map f (Ideal.span E)
  let V := Submodule.span ℂ E
  let x : ι → A (Vars k e) →ₐ[ℂ] ℂ := fun i => aeval (v i)
  have inj : Function.Injective x := by
    intro i j h
    apply hi
    funext l
    simpa [x] using DFunLike.congr_fun h (X l)
  have ex (i : ι) (q : A (Vars k e)) : x i q = eval (v i) q := by simp [x, aeval_eq_eval]
  let L : A (Vars k e) →ₗ[ℂ] (ι × Fin n → ℂ) := LinearMap.pi (fun a => functional D (x a.1) a.2)
  have hL : Function.Surjective L := by
    intro b
    obtain ⟨q,hq⟩ := interpolate D x inj n (by simpa only [ex] using hd)
      (fun i j => if h : j < n then b (i,⟨j,h⟩) else 0)
    refine ⟨q,?_⟩
    funext a
    exact (hq a.1 a.2 a.2.isLt).trans (dite_eq_left a.2.isLt)
  have hk (q : A (Vars k e)) (hq : f q ∈ I) : L q = 0 := by
    obtain ⟨⟨⟨p,hp⟩,⟨w,hw⟩⟩,heq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers u) R).mp hq
    change f q * f w = f p at heq
    rw [← map_mul] at heq
    have hqp := IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors hu) heq
    funext a
    have hw' : x a.1 w ≠ 0 := by
      obtain ⟨j,rfl⟩ := hw
      rw [map_pow, ex]
      exact pow_ne_zero _ (hv _)
    apply jet_cancel D (x a.1) (n := n) q w hw' _ a.2 a.2.isLt
    rw [hqp]
    exact jet_span D _ (fun y hy j hj' => by rw [functional_iter, ex]; exact hj _ y hy j hj') _ hp
  have hI : I ≠ ⊤ := by
    intro hi'
    have h := congrFun (hk 1 (by rw [hi']; trivial)) (i₀, ⟨0,hn⟩)
    change functional D (x i₀) 0 1 = 0 at h
    simp at h
  have hV : Ideal.span (f '' (V : Set _)) = I := by
    rw [← Ideal.map_span, show Ideal.span (V : Set _) = Ideal.span E from span_eq E]
  have hf : {z | z ∈ zeroLocus ℂ (I.comap f) ∧ eval z u ≠ 0}.Finite := by
    apply hfin.subset
    rintro z ⟨hz,hzu⟩
    refine ⟨hzu, fun q hq => ?_⟩
    rw [← aeval_eq_eval]
    exact mem_zeroLocus_iff.mp hz q (Ideal.le_comap_map (Ideal.subset_span hq))
  have hr := affine_bound (u := u) he hT hS V (Submodule.span_le.mpr (fun q hq => hb q hq))
    I hI hV hf L hL hk
  simpa only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using hr
end
end MatveevTwoLogsComplex.Internal.Bez

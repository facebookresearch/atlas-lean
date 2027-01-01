/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RegularStarEntropy
public import Mathlib.Analysis.Fourier.ZMod
import MathlibExt.Analysis.Fourier.ZModAddCharSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Fourier coefficients of arrangements with fixed multiplicities

We take the unnormalized Fourier transform of the indicator of `arrangements x` on `I → ZMod p`.
The coefficient at `f` is constant on `arrangements f`, so Parseval bounds its modulus by
`√(p^|I| · |arrangements x| / |arrangements f|)`. Near a constant frequency we instead delete
one nonzero frequency at a time.
-/

noncomputable section
namespace MathlibExt.Combinatorics.RegularPairing
open Finset Equiv Real Filter Topology MathlibExt.InformationTheory.MethodOfTypes
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {p d : ℕ} [NeZero p]

/-- A word's multiset of symbols, independent of the enumeration of the positions. -/
@[expose] public def profile (x : I → ZMod p) := seqType (x ∘ (Fintype.equivFin I).symm)

variable [DecidableEq I]

/-- Arrangements of a population of colors on a fixed finite set of positions. -/
@[expose] public def arrangements (x : I → ZMod p) :=
  univ.filter fun y ↦ profile y = profile x

omit [DecidableEq I] [NeZero p] in
/-- Permuting the positions of a word preserves the multiset of its colors. -/
private lemma profile_perm (x : I → ZMod p) (e : Perm I) : profile (x ∘ e) = profile x := by
  let f := Fintype.equivFin I
  simpa [profile, f, Function.comp_def] using seqType_comp_perm (x ∘ f.symm)
    (f.symm.trans (e.trans f))

omit [DecidableEq I] [NeZero p] in
/-- Words of the same color profile differ by a permutation of their positions. -/
public lemma profile_eq {x y : I → ZMod p} (h : profile y = profile x) :
    ∃ e : Perm I, x ∘ e = y := by
  obtain ⟨e,he⟩ := exists_perm_of_seqType_eq h
  let f := Fintype.equivFin I
  exact ⟨f.trans (e.trans f.symm), funext fun i ↦ by simpa [f] using congrFun he (f i)⟩

private lemma size (x : I → ZMod p) : #(arrangements x) = #(typeClass (profile x)) := by
  exact card_equiv ((Fintype.equivFin I).arrowCongr (Equiv.refl (ZMod p)))
    fun y ↦ by simp only [arrangements, mem_filter, mem_univ, true_and, mem_typeClass]; rfl

omit [DecidableEq I] [NeZero p] in
private lemma freq (x : I → ZMod p) (a : ZMod p) :
    ((profile x : Multiset _).count a) = #(univ.filter (fun i ↦ x i = a)) := by
  rw [profile, count_seqType, Fintype.card_subtype]
  exact card_equiv (Fintype.equivFin I).symm (fun i ↦ by simp)

private lemma sum_of_profile {M : Type} [AddCommMonoid M] (f : ZMod p → M)
    {x y : I → ZMod p} (h : y ∈ arrangements x) : ∑ i, f (y i) = ∑ i, f (x i) := by
  obtain ⟨e,rfl⟩ := profile_eq (mem_filter.mp h).2
  exact Equiv.sum_comp e (fun i ↦ f (x i))

local notation "ψ" => (ZMod.stdAddChar (N := p))

/-- Character orthogonality for any finite family of equations. -/
private lemma char_sum (x : I → ZMod p) :
    ∑ t : I → ZMod p, ψ (∑ i, t i * x i) = if ∀ i, x i = 0 then (p : ℂ)^Fintype.card I else 0 := by
  simpa only [mul_comm, funext_iff, Pi.zero_apply] using MetaMathlibExt.sum_stdAddChar_dot x

private def coeff (x f : I → ZMod p) := ∑ y ∈ arrangements x, ψ (∑ i, f i * y i)

private lemma invariant (x f : I → ZMod p) (e : Perm I) : coeff x (f ∘ e) = coeff x f := by
  let g := e.arrowCongr (Equiv.refl (ZMod p))
  refine sum_equiv g (fun y ↦ ?_) (fun y _ ↦ ?_)
  · change y ∈ arrangements x ↔ y ∘ e.symm ∈ arrangements x
    simp [arrangements, profile_perm]
  · congr 1
    exact Fintype.sum_equiv e _ _ fun i ↦ by simp [g]

private lemma orbit_bound (x f : I → ZMod p) :
    (#(arrangements f) : ℝ) * ‖coeff x f‖ ^ 2 ≤ (p : ℝ) ^ Fintype.card I * #(arrangements x) := by
  have total : ∑ g, coeff x g * conj (coeff x g) = (p : ℂ)^Fintype.card I * #(arrangements x) := by
    unfold coeff
    simp_rw [map_sum, sum_mul, mul_sum, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
      ← sub_eq_add_neg, ← sum_sub_distrib, ← mul_sub]
    rw [sum_comm]
    have row (y) (hy : y ∈ arrangements x) :
        ∑ g : I → ZMod p, ∑ z ∈ arrangements x, ψ (∑ i, g i * (y i - z i)) =
        (p : ℂ)^Fintype.card I := by
      rw [sum_comm, sum_eq_single_of_mem y hy]
      · simp [ZMod.card]
      · intro z _ hz
        have h : ¬∀ i, y i - z i = 0 := fun h ↦ hz (funext fun i ↦ (sub_eq_zero.mp (h i)).symm)
        simpa only [ite_eq_right h] using char_sum (fun i ↦ y i - z i)
    rw [sum_congr rfl row, sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum] at total
  have he : ∑ g, ‖coeff x g‖ ^ 2 = (p : ℝ) ^ Fintype.card I * #(arrangements x) := by
    apply Complex.ofReal_injective; simpa using total
  rw [← he, ← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ (arrangements f))
    (fun _ _ _ ↦ sq_nonneg _))
  intro g hg
  obtain ⟨e, rfl⟩ := profile_eq (mem_filter.mp hg).2
  rw [invariant]

private def nz (f : I → ZMod p) := univ.filter (fun i ↦ f i ≠ 0)

private def bump (g : I → ZMod p) (b : ZMod p) (j i : I) := g i + if i = j then b else 0

private lemma deletion (x g : I → ZMod p) (b : ZMod p) (i : I) (hi : g i = 0) :
    (Fintype.card I - (#(nz g) : ℂ)) * coeff x (bump g b i) =
      (∑ j, ψ (b * x j)) * coeff x g - ∑ j ∈ nz g, coeff x (bump g b j) := by
  have sum : ∑ j, coeff x (bump g b j) = (∑ j, ψ (b * x j)) * coeff x g := by
    unfold coeff
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y hy ↦ ?_
    rw [← sum_of_profile (fun z ↦ ψ (b * z)) hy, sum_mul]
    exact sum_congr rfl fun j _ ↦ by
      simp only [bump, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
        ite_true, AddChar.map_add_eq_mul]
      rw [mul_comm]
  have same (j) (hj : j ∈ (nz g)ᶜ) : coeff x (bump g b j) = coeff x (bump g b i) := by
    have h : g j = 0 := by simpa [nz] using hj
    have eq : bump g b j = (bump g b i) ∘ swap i j := by
      funext a; simp only [bump, Function.comp_apply, swap_apply_def]; grind
    rw [eq, invariant]
  rw [← sum, ← sum_add_sum_compl (nz g), add_sub_cancel_left, sum_congr rfl same, sum_const,
    card_compl, nsmul_eq_mul, Nat.cast_sub (card_le_univ _)]

private lemma low_bound (x : I → ZMod p) (K : ℕ) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1)
    (hk : (4 : ℝ) * K ≤ Fintype.card I * u ^ 2)
    (hx : ∀ b : ZMod p, b ≠ 0 → ‖∑ j, ψ (b * x j)‖ ≤ Fintype.card I * u / 4)
    (f : I → ZMod p) (hf : #(nz f) ≤ K) :
    ‖coeff x f‖ ≤ #(arrangements x) * u ^ #(nz f) := by
  induction hr : #(nz f) using Nat.strong_induction_on generalizing f with
  | ind r ih =>
  cases r with
  | zero =>
    apply (norm_sum_le _ _).trans
    simp [AddChar.norm_apply]
  | succ r =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(nz f) by omega)
    have hb := (mem_filter.mp hi).2
    let g := Function.update f i 0
    have gi : g i = 0 := by simp [g]
    have e : nz g = (nz f).erase i := by
      ext j; by_cases h : j = i <;> simp [nz, g, h, and_comm]
    have size : #(nz g) = r := by rw [e, card_erase_of_mem hi]; omega
    have eq : bump g (f i) i = f := by
      funext j; by_cases h : j = i <;> simp [bump, g, h]
    have hi' := ih r (by omega) g (by omega) size
    have small (j) (hj : j ∈ nz g) : ‖coeff x (bump g (f i) j)‖ * u ≤
        #(arrangements x) * u ^ r := by
      have le : nz (bump g (f i) j) ⊆ nz g := by
        intro k h; by_cases he : k = j
        · rwa [he]
        · exact mem_filter.mpr ⟨mem_univ _, by simpa [bump, he] using (mem_filter.mp h).2⟩
      have ge : (nz g).erase j ⊆ nz (bump g (f i) j) := by
        intro k h; obtain ⟨hne,hk⟩ := mem_erase.mp h
        exact mem_filter.mpr ⟨mem_univ _, by simpa [bump, hne] using (mem_filter.mp hk).2⟩
      have h₁ := card_le_card le
      have h₂ := card_le_card ge
      rw [card_erase_of_mem hj] at h₂
      refine (mul_le_mul_of_nonneg_right (ih _ (by omega) _ (by omega) rfl) hu.le).trans ?_
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.le hu' (by omega)) (by positivity)
    let M : ℝ := Fintype.card I
    let A : ℝ := #(arrangements x) * u ^ r
    have na : 0 ≤ A := by unfold A; positivity
    have rk : (r : ℝ) < K := by exact_mod_cast (show r < K by omega)
    have mk : (4 : ℝ) * K ≤ M := hk.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hu.le hu'))
    have hpos : 0 < M - r := by linarith
    have b := deletion x g (f i) i gi
    rw [eq, size] at b
    have a := norm_sub_le ((∑ j, ψ (f i * x j)) * coeff x g)
      (∑ j ∈ nz g, coeff x (bump g (f i) j))
    rw [← b, norm_mul, norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at a
    have st := (mul_le_mul_of_nonneg_right (norm_sum_le (nz g)
      (fun j ↦ coeff x (bump g (f i) j))) hu.le)
    rw [sum_mul] at st
    have sc := st.trans (sum_le_card_nsmul _ _ _ small)
    rw [size, nsmul_eq_mul] at sc
    have first := mul_le_mul (hx _ hb) hi' (norm_nonneg _) (by positivity)
    rw [pow_succ, ← mul_assoc]
    apply (mul_le_mul_iff_right₀ hpos).mp
    apply (mul_le_mul_iff_left₀ hu).mp
    change _ ≤ (M - r) * (A * u) * u
    have q : (r : ℝ) * A ≤ M * u ^ 2 / 4 * A :=
      mul_le_mul_of_nonneg_right (by unfold M; linarith) na
    have e' : M / 2 ≤ M - r := by linarith
    change (M - r) * _ ≤ _ at a
    change _ ≤ M * u / 4 * A at first
    change _ ≤ (r : ℝ) * A at sc
    linarith only [mul_le_mul_of_nonneg_right a hu.le, mul_le_mul_of_nonneg_right first hu.le,
      sc, q, mul_le_mul_of_nonneg_right e' (show 0 ≤ A * u ^ 2 by positivity)]

private abbrev rep (d : ℕ) (t : I → ZMod p) (i : I × Fin d) := t i.1

private lemma repeat_size (t : I → ZMod p) :
    #(arrangements t) ^ d ≤ #(arrangements (rep d t)) := by
  let f (w : Fin d → ↥(arrangements t)) (i : I × Fin d) := (w i.2).val i.1
  have mem (w) : f w ∈ arrangements (rep d t) := by
    choose e he using fun j ↦ profile_eq (mem_filter.mp (w j).property).2
    let g := fun i : I × Fin d ↦ (e i.2 i.1, i.2)
    let h := fun i : I × Fin d ↦ ((e i.2).symm i.1, i.2)
    let a : Perm (I × Fin d) := ⟨g, h, fun i ↦ by simp [h, g], fun i ↦ by simp [h, g]⟩
    have eq : f w = rep d t ∘ a := funext fun i ↦ (congrFun (he i.2) i.1).symm
    exact mem_filter.mpr ⟨mem_univ _, eq ▸ profile_perm (rep d t) a⟩
  let F := fun w ↦ (⟨f w,mem w⟩ : ↥(arrangements (rep d t)))
  have inj : Function.Injective F := by
    intro x y he; funext j; apply Subtype.ext; funext i
    exact congrFun (congrArg Subtype.val he) (i,j)
  simpa using Fintype.card_le_of_injective F inj

private lemma shift (y : I → ZMod p) (f : I → ZMod p) (a : ZMod p) :
    ‖coeff y f‖ = ‖coeff y (fun i ↦ f i - a)‖ := by
  have e : coeff y f = coeff y (fun i ↦ f i - a) * ψ (∑ i, a * y i) := by
    unfold coeff; rw [sum_mul]
    apply sum_congr rfl; intro x hx
    rw [← AddChar.map_add_eq_mul, ← sum_of_profile (fun b ↦ a * b) hx, ← sum_add_distrib]
    simp [sub_mul]
  rw [e, norm_mul, AddChar.norm_apply, mul_one]

omit [DecidableEq I] in
private lemma minority [Nonempty I] (t : I → ZMod p) :
    ∃ a, let k := #(univ.filter fun i ↦ t i ≠ a)
         let N : ℝ := Fintype.card I
         k / N ≤ 1 - 1 / p ∧ (k : ℝ) * -log (k / N) ≤
           N * ∑ b, negMulLog (empirical (profile t) b) := by
  have : NeZero (Fintype.card I) := ⟨Fintype.card_pos.ne'⟩
  let q := empirical (profile t)
  obtain ⟨a, _, ha⟩ := exists_max_image univ q univ_nonempty
  refine ⟨a, ?_⟩; intro k N
  have h : ∑ b, q b = 1 := sum_empirical (NeZero.ne _) _
  have np : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have e : k / N = 1 - q a := by
    unfold q empirical k N
    rw [freq, eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, add_comm,
      card_filter_add_card_filter_not, card_univ, div_self np.ne']
  constructor
  · have hm := sum_le_card_nsmul _ _ _ ha
    rw [h, card_univ, ZMod.card, nsmul_eq_mul, mul_comm] at hm
    rw [e]; exact sub_le_sub_left ((div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))).mpr hm) _
  have m : ∑ b ∈ univ.erase a, q b = k / N := by rw [sum_erase_eq_sub (mem_univ a), h, e]
  have nn := fun b ↦ empirical_nonneg (profile t) b
  have nonpos (b) : q b ≤ 1 := (single_le_sum (fun b _ ↦ nn b) (mem_univ b)).trans_eq h
  have le (b) (hb : b ∈ univ.erase a) : q b * -log (k / N) ≤ negMulLog (q b) := by
    simp only [negMulLog_def, neg_mul, mul_neg]
    by_cases zb : q b = 0
    · simp [zb]
    refine neg_le_neg (mul_le_mul_of_nonneg_left (log_le_log (lt_of_le_of_ne (nn b)
      (Ne.symm zb)) ?_) (nn b))
    exact (single_le_sum (fun z _ ↦ nn z) hb).trans_eq m
  have l := sum_le_sum le
  rw [← sum_mul, m, sum_erase_eq_sub (mem_univ a)] at l
  have n0 : 0 ≤ negMulLog (q a) := by
    simp only [negMulLog_def, neg_mul]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (nn a) (log_nonpos (nn a) (nonpos a)))
  have g := mul_le_mul_of_nonneg_left (l.trans (sub_le_self _ n0)) np.le
  rwa [← mul_assoc, mul_div_cancel₀ _ np.ne'] at g

private lemma population (x : I → ZMod p) (N J : ℕ) (C : ℝ)
    (hN : 2 ≤ N) (hl : N ≤ Fintype.card I) (hh : Fintype.card I + 1 ≤ N ^ 2)
    (hJ : (p : ℝ) ^ 2 * C ^ 2 + 2 * p ≤ J)
    (hw : ∀ a, |(#(univ.filter fun i ↦ x i = a) : ℝ) - Fintype.card I / (p : ℝ)| ≤
      C * √(N * log N)) :
    (p : ℝ) ^ Fintype.card I ≤ (N : ℝ) ^ J * #(arrangements x) ∧
    ∀ b : ZMod p, b ≠ 0 → ‖∑ j, ψ (b * x j)‖ ≤ p * (C * √(N * log N)) := by
  let M : ℝ := Fintype.card I
  let q := empirical (profile x)
  let W := C * √(N * log N)
  have nn : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have ln := log_nonneg nn
  have pos : 0 < M := Nat.cast_pos.mpr (by omega)
  have nz : NeZero (Fintype.card I) := ⟨by omega⟩
  have pp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have low : (N : ℝ) ≤ M := Nat.cast_le.mpr hl
  have eq (a) : M * q a = (#(univ.filter fun i ↦ x i = a) : ℝ) := by
    unfold q empirical; rw [freq]; exact mul_div_cancel₀ _ pos.ne'
  have win (a) : |M * q a - M / p| ≤ W := by rw [eq]; exact hw a
  have mass : ∑ a, q a = 1 := sum_empirical nz.out _
  constructor
  · have bound (a) : M * (q a * log p - negMulLog (q a)) ≤
        (M * q a - M / p) + p * C ^ 2 * log N := by
      have sqb : (M * q a - M / p) ^ 2 ≤ C ^ 2 * (N * log N) := by
        have h := sq_le_sq.mpr ((win a).trans (le_abs_self _))
        rwa [show W ^ 2 = _ from mul_pow C _ 2, sq_sqrt (by positivity)] at h
      have b : M * (q a * (p * q a - 1)) ≤ (M * q a - M / p) + p * C ^ 2 * log N := by
        apply (mul_le_mul_iff_right₀ pos).mp
        have r : M * (M * (q a * (p * q a - 1))) =
            M * (M * q a - M / p) + p * (M * q a - M / p) ^ 2 := by field_simp; ring
        rw [r, mul_add M (M * q a - _)]
        have nn' : 0 ≤ (p : ℝ) * C ^ 2 * log N := by positivity
        exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left sqb pp.le).trans
          (by linarith only [mul_le_mul_of_nonneg_right low nn']))
      refine le_trans (mul_le_mul_of_nonneg_left ?_ pos.le) b
      have qa := empirical_nonneg (profile x) a
      change 0 ≤ q a at qa
      rcases qa.eq_or_lt with h|h
      · simp [← h, negMulLog_def]
      have h' := log_le_sub_one_of_pos (mul_pos pp h)
      rw [log_mul pp.ne' h.ne'] at h'
      simp only [negMulLog_def]; linarith [mul_le_mul_of_nonneg_left h' qa]
    have gap := sum_le_sum (s := univ) (fun a _ ↦ bound a)
    rw [← mul_sum, sum_sub_distrib, ← sum_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      mass, sum_const, sum_const, card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul,
      mul_div_cancel₀ _ pp.ne', mul_one, sub_self, zero_add, one_mul] at gap
    let E := ∑ a, negMulLog (q a)
    have h : M * log p ≤ M * E + (J - (2 : ℝ) * p) * log N := by
      unfold E; linarith only [gap, mul_le_mul_of_nonneg_right hJ ln]
    have e := exp_le_exp.mpr (show M*log p + 2*p*log N ≤ M*E + J*log N by linarith)
    have h' := exp_le_pow_mul_card_typeClass nz.out (profile x)
    rw [ZMod.card, ← size] at h'
    have aux' : exp (M * E) ≤ ((N : ℝ) ^ 2)^p * #(arrangements x) :=
      h'.trans (by gcongr; exact_mod_cast hh)
    unfold M at e
    rw [exp_add, exp_add, exp_nat_mul, exp_log pp,
      show (2:ℝ)*p*log N = p*(2*log N) by ring, exp_nat_mul, exp_nat_mul _ J,
      exp_log (by positivity), two_mul (log _), exp_add, exp_log (by positivity), ← sq] at e
    apply (mul_le_mul_iff_left₀ (show 0 < ((N : ℝ) ^ 2)^p by positivity)).mp
    refine e.trans ((mul_le_mul_of_nonneg_right aux' (by positivity)).trans_eq ?_); ring
  · intro b hb
    have z : ∑ a : ZMod p, ψ (b * a) = 0 := by
      simp_rw [mul_comm b, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
      simp [hb]
    have e : ∑ j, ψ (b * x j) = ∑ a, ((M * q a - M / p : ℝ) : ℂ) * ψ (b * a) := by
      rw [← sum_fiberwise univ x (fun j ↦ ψ (b * x j))]
      simp_rw [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, z, mul_zero, sub_zero]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [sum_congr rfl (g := fun _ ↦ ψ (b * a)) (fun i hi ↦ by rw [(mem_filter.mp hi).2]),
        sum_const, nsmul_eq_mul, eq, Complex.ofReal_natCast]
    rw [e]
    simpa only [sum_const, card_univ, nsmul_eq_mul, ZMod.card] using
      norm_sum_le_of_le univ (f := fun a ↦
      ((M * q a - M / p : ℝ) : ℂ) * ψ (b * a)) (n := fun _ ↦ W)
      (fun a _ ↦ by rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real,
          Real.norm_eq_abs]; exact win a)

private abbrev limExp (J p : ℕ) := J + 2 * (2*p+1)

private lemma high (hd : 3 ≤ d) (x : I × Fin d → ZMod p) {J : ℕ}
    (N : ℕ) (hn : 2 ≤ N)
    (hx : (p : ℝ) ^ Fintype.card (I × Fin d) ≤ (N : ℝ) ^ J * #(arrangements x))
    (t : I → ZMod p) (ht : N ^ limExp J p ≤ #(arrangements t)) :
    ‖coeff x (rep d t)‖ * #(arrangements t) * (N : ℝ)^(2*p+1) ≤ #(arrangements x) := by
  let A : ℝ := #(arrangements x)
  let B : ℝ := #(arrangements t)
  let w := ‖coeff x (rep d t)‖
  have one : 1 ≤ B := Nat.one_le_cast.mpr (card_pos.mpr ⟨t, by simp [arrangements]⟩)
  have hb : B^3 ≤ (#(arrangements (rep d t)) : ℝ) :=
    (pow_le_pow_right₀ one hd).trans (by unfold B; exact_mod_cast (repeat_size (d := d) t))
  have base := (mul_le_mul_of_nonneg_right hb (sq_nonneg w)).trans
    ((orbit_bound x (rep d t)).trans (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)))
  have lo : (N : ℝ) ^ J * ((N : ℝ)^(2*p+1)) ^ 2 ≤ B := by
    rw [← pow_mul, mul_comm (2*p+1), ← pow_add]
    unfold B
    exact_mod_cast (show N^(J+2*(2*p+1)) ≤ #(arrangements t) from ht)
  have np : 0 < (N : ℝ) ^ J := pow_pos (by exact_mod_cast (by omega : 0 < N)) _
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  apply (mul_le_mul_iff_right₀ np).mp
  change (N : ℝ) ^ J * (w * B * _ ) ^ 2 ≤ (N : ℝ) ^ J * A ^ 2
  change B^3 * w ^ 2 ≤ (N : ℝ) ^ J * A * A at base
  linarith only [base, mul_le_mul_of_nonneg_right lo (sq_nonneg (w*B))]

private def weight (u : ℝ) (t : I → ZMod p) (a : ZMod p) :=
  ∏ i, if t i = a then (1 : ℝ) else u ^ d

private lemma sum_weight (d : ℕ) {u : ℝ} (hu : 0 < u) :
    ∑ t : I → ZMod p, ∑ a, weight (d := d) u t a ≤
      (p : ℝ) * exp (Fintype.card I * (p * u ^ d)) := by
  rw [sum_comm]
  apply le_trans (sum_le_card_nsmul _ _ (exp (Fintype.card I * (p * u ^ d))) ?_)
  · simp [ZMod.card]
  intro a _
  unfold weight
  rw [← Fintype.prod_sum (fun _ : I ↦ fun b : ZMod p ↦ if b = a then (1 : ℝ) else u ^ d),
    prod_const, card_univ, exp_nat_mul]
  refine pow_le_pow_left₀ (sum_nonneg fun b _ ↦ by split <;> positivity) ?_ _
  apply le_trans _ (add_one_le_exp _)
  have le (b : ZMod p) (_ : b ∈ univ) : (if b = a then (1 : ℝ) else u ^ d) ≤
      u ^ d + if b = a then 1 else 0 := by split <;> simp [hu.le, pow_nonneg]
  simpa [sum_add_distrib, ZMod.card] using sum_le_sum le

private abbrev threshold (J p : ℕ) := limExp J p + 2*p

private lemma low [Nonempty I] (x : I × Fin d → ZMod p) {J K : ℕ} {u : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1)
    (N : ℕ) (h : N = Fintype.card I) (hn : 2 ≤ N)
    (hb : ∀ n k : ℕ, 0 < n → (k : ℝ) / n ≤ exp (-(1 / (p : ℝ))) →
      k * -log ((k : ℝ) / n) ≤ threshold J p * log n → k ≤ K)
    (hk : (4 : ℝ) * ↑(K * d) ≤ Fintype.card (I × Fin d) * u ^ 2)
    (hx : ∀ b : ZMod p, b ≠ 0 → ‖∑ j, ψ (b * x j)‖ ≤ Fintype.card (I × Fin d) * u / 4)
    (t : I → ZMod p) (ht : #(arrangements t) < N ^ limExp J p) :
    ‖coeff x (rep d t)‖ ≤ #(arrangements x) * ∑ a, weight (d := d) u t a := by
  subst N
  let N := Fintype.card I
  obtain ⟨a,ha⟩ := minority t
  let k := #(univ.filter fun i ↦ t i ≠ a)
  have hN : 0 < N := Fintype.card_pos
  have e : k ≤ K := by
    refine hb _ _ hN (ha.1.trans (one_sub_le_exp_neg _)) (ha.2.trans ?_)
    apply exp_le_exp.mp
    rw [exp_nat_mul (log _) (threshold J p), exp_log (Nat.cast_pos.mpr hN), threshold,
      pow_add, pow_mul (↑N : ℝ) 2, mul_comm ((N : ℝ) ^ limExp J p)]
    have b := exp_le_pow_mul_card_typeClass hN.ne' (profile t)
    rw [ZMod.card, ← size] at b
    refine b.trans (mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (by positivity))
    · exact pow_le_pow_left₀ (by positivity) (by norm_cast; unfold N; nlinarith) _
    · exact_mod_cast ht.le
  let f := fun j : I × Fin d ↦ t j.1 - a
  have c : #(nz f) = k * d := by
    have eq : nz f = (univ.filter fun i ↦ t i ≠ a) ×ˢ (univ : Finset (Fin d)) := by
      ext; simp [nz, f, sub_eq_zero]
    simp [eq, k]
  rw [shift _ _ a]
  refine (low_bound x (K*d) u hu hu' hk hx f (by rw [c]; gcongr)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have eq : u ^ #(nz f) = weight (d := d) u t a := by
    rw [c, mul_comm, pow_mul, weight]
    simp_rw [← ite_not (t _ = a), ← prod_filter]
    simp [k]
  rw [eq]
  exact single_le_sum (fun _ _ ↦ prod_nonneg fun _ _ ↦ by split <;> positivity) (mem_univ a)

private lemma total_bound [Nonempty I] (hd : 3 ≤ d) (x : I × Fin d → ZMod p) {J K : ℕ} {u : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) (N : ℕ) (h : N = Fintype.card I) (hn : 2 ≤ N)
    (hb : ∀ n k : ℕ, 0 < n → (k : ℝ) / n ≤ exp (-(1 / (p : ℝ))) →
      k * -log ((k : ℝ) / n) ≤ threshold J p * log n → k ≤ K)
    (hk : (4 : ℝ) * ↑(K * d) ≤ Fintype.card (I × Fin d) * u ^ 2)
    (hx : ∀ b : ZMod p, b ≠ 0 → ‖∑ j, ψ (b * x j)‖ ≤ Fintype.card (I × Fin d) * u / 4)
    (hy : (p : ℝ) ^ Fintype.card (I × Fin d) ≤ (N : ℝ) ^ J * #(arrangements x)) :
    ∑ t, ‖coeff x (rep d t)‖ ≤ #(arrangements x) *
      ((N : ℝ)⁻¹ + p * exp (N * (p * u ^ d))) := by
  subst N
  let N := Fintype.card I
  let A := (#(arrangements x) : ℝ)
  let g (t : I → ZMod p) := ‖coeff x (rep d t)‖ - A * ∑ a, weight (d := d) u t a
  have pN : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have nn : 0 ≤ A := Nat.cast_nonneg _
  have lim (t) : g t * #(arrangements t) * (N : ℝ)^(2*p+1) ≤ A := by
    rcases le_or_gt (N^limExp J p) #(arrangements t) with e|e
    · refine le_trans ?_ (high hd x N hn hy t e)
      gcongr
      exact sub_le_self _ (mul_nonneg nn (sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ by
        split <;> positivity))
    · have h' : g t ≤ 0 := sub_nonpos.mpr (low x hu hu' N rfl hn hb hk hx t e)
      exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h'
        (Nat.cast_nonneg _)) (by positivity)).trans nn
  have bound (s : Sym (ZMod p) N) :
      (∑ t : I → ZMod p with profile t = s, g t) ≤ A / (N : ℝ)^(2*p+1) := by
    let S := univ.filter fun t : I → ZMod p ↦ profile t = s
    rcases eq_empty_or_nonempty S with e|he
    · change (∑ t ∈ S, _) ≤ _; rw [e, sum_empty]; positivity
    obtain ⟨t,ht,max⟩ := exists_max_image S g he
    refine (sum_le_card_nsmul S g _ max).trans ?_
    rw [nsmul_eq_mul, mul_comm, le_div_iff₀ (by positivity),
      show S = arrangements t by unfold S arrangements; rw [(mem_filter.mp ht).2]]
    exact lim t
  have all := sum_le_card_nsmul univ _ _ (fun s _ ↦ bound s)
  rw [sum_fiberwise, nsmul_eq_mul, card_univ] at all
  have card : (Fintype.card (Sym (ZMod p) N) : ℝ) ≤ (N : ℝ)^(2*p) := by
    rw [pow_mul]; have a := card_sym_le_pow (α := ZMod p) (n := N)
    rw [ZMod.card] at a
    exact_mod_cast a.trans (Nat.pow_le_pow_left (by unfold N; nlinarith) p)
  have tail : (∑ t, g t) ≤ A * (N : ℝ)⁻¹ := by
    refine all.trans ((mul_le_mul_of_nonneg_right card (by positivity)).trans_eq ?_)
    rw [pow_succ]; field_simp
  unfold g at tail
  rw [sum_sub_distrib, ← mul_sum] at tail
  rw [mul_add]
  exact (sub_le_iff_le_add.mp tail).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sum_weight d hu) nn))

private lemma scales (p d K : ℕ) (hd : 3 ≤ d) {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ 4 * ↑(K*d) ≤ N * u ^ 2 ∧
      p * (C * √(N * log N)) ≤ N * u / 4 ∧
      (N : ℝ)⁻¹ + p * exp (N * (p * u ^ d)) ≤ p + ε := by
  have top := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp tendsto_natCast_atTop_atTop
  have zero := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp tendsto_natCast_atTop_atTop
  have tail := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ + p * exp (p * (N : ℝ)^(-(1/5 : ℝ))))
      atTop (𝓝 (p : ℝ)) := by
    simpa using (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.add
      (((zero.const_mul (p : ℝ)).rexp).const_mul (p : ℝ)))
  filter_upwards [eventually_ge_atTop 1, top.eventually (eventually_ge_atTop
    ((4 : ℝ) * ↑(K * d))),
    (tail.const_mul (16 * (p:ℝ) ^ 2 * C ^ 2)).eventually (ge_mem_nhds (by simp :
      16 * (p:ℝ) ^ 2 * C ^ 2 * 0 < 1)), lim.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))]
    with N hn hK hL hlim
  let x := (N : ℝ)
  have nx : 1 ≤ x := Nat.one_le_cast.mpr hn
  have px : 0 < x := by linarith
  let u := x ^ (-2/5 : ℝ)
  have hu : 0 < u := rpow_pos_of_pos px _
  have le : u ≤ 1 := rpow_le_one_of_one_le_of_nonpos nx (by norm_num)
  have h₂ : x * u ^ 2 = x ^ (1/5 : ℝ) := by
    unfold u; rw [sq, ← rpow_add px, mul_comm, ← rpow_add_one px.ne']; norm_num
  have h₃ : x * u ^ 3 = x ^ (-(1/5 : ℝ)) := by
    rw [pow_succ, ← mul_assoc, h₂, ← rpow_add px]; norm_num
  refine ⟨u, hu, le, le_trans hK h₂.ge, ?_, le_trans ?_ hlim⟩
  · change 16 * (p:ℝ) ^ 2 * C ^ 2 * (log x / x^(1/5:ℝ)) ≤ 1 at hL
    rw [← mul_div_assoc, div_le_iff₀ (rpow_pos_of_pos px _), one_mul, ← h₂] at hL
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (mul_nonneg px.le (log_nonneg nx))]
    change (p:ℝ) ^ 2 * (C ^ 2 * (x * log x)) ≤ (x*u/4) ^ 2
    linarith only [mul_le_mul_of_nonneg_left hL px.le]
  · rw [mul_left_comm (N : ℝ) (p : ℝ), ← h₃]
    gcongr _ + _ * exp (_ * (_ * ?_))
    exact pow_le_pow_of_le_one hu.le le hd

/-- Fix a block size `d ≥ 3`, a modulus `p > 0`, a real `C`, and `ε > 0`. For all sufficiently
large `N`, consider any population of `Nd` colors in `ZMod p` in which each color count differs
from `Nd/p` by at most `C √(N log N)`. Among its arrangements in `N` labeled blocks of size `d`,
the fraction with every block sum zero is at most `(p + ε)/p^N`. -/
public theorem zero_blocks (d p : ℕ) [NeZero p] (hd : 3 ≤ d) (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = N →
      ∀ x : I × Fin d → ZMod p, (∀ a, |(#(univ.filter fun i ↦ x i = a) : ℝ) -
        Fintype.card (I × Fin d) / (p : ℝ)| ≤ C * √(N * log N)) →
      (#((arrangements x).filter fun y ↦ ∀ i, ∑ j, y (i,j) = 0) : ℝ) * p ^ N ≤
        #(arrangements x) * (p + ε) := by
  have pp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  obtain ⟨J,hJ⟩ := exists_nat_gt ((p:ℝ) ^ 2 * C ^ 2 + 2*p)
  have tp : (0:ℝ) < threshold J p := by unfold threshold limExp; positivity
  obtain ⟨K,hb⟩ := bounded_weight tp (show 0 < 1 / (p:ℝ) by positivity)
  filter_upwards [scales p d K (C := C) hd hε, eventually_ge_atTop (d+1)]
    with N sc hn I _ _ he x hw
  have hi : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u,hu,le,hk,hx,hlim⟩ := sc
  have lo : N ≤ Fintype.card (I × Fin d) := by simp [he]; nlinarith
  obtain ⟨h₁,h₂⟩ := population x N J C (by omega) lo (by simp [he]; nlinarith) hJ.le hw
  have bound := total_bound hd x hu le N he.symm (by omega) hb
    (hk.trans (by gcongr)) (fun b h ↦ (h₂ b h).trans (hx.trans (by gcongr))) h₁
  have eq : ∑ t, coeff x (rep d t) =
      (#((arrangements x).filter fun y ↦ ∀ i, ∑ j, y (i,j) = 0) : ℂ) * p^N := by
    unfold coeff
    rw [sum_comm, card_filter, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun y _ ↦ ?_
    simp_rw [Fintype.sum_prod_type, rep, ← mul_sum]
    rw [char_sum (fun i ↦ ∑ j, y (i,j)), he]; split <;> simp
  have b := (norm_sum_le _ _).trans bound
  rw [eq, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast] at b
  exact b.trans (mul_le_mul_of_nonneg_left hlim (Nat.cast_nonneg _))

end MathlibExt.Combinatorics.RegularPairing

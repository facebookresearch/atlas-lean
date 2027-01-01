/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sharp power-weighted Schur inequality for disk-zero-free polynomials

For $0<a<1$ and roots $z$ with $|z|\ge1$, Révész's comparison on $[a,1]$ uses $2/(1+a)$ for each
root factor. Here the stronger factor $(1+t)/(1+a)$ is proved at each $t\in[a,1]$; for $t>a$
equality forces the root to be $-1$.
-/

public noncomputable section
namespace Polynomial
open Complex Real Set
namespace Revesz

private abbrev IccOne := Icc (-1 : ℝ) 1
private def peak (f : ℝ → ℝ) := sSup (f '' IccOne)
private def weight (s x : ℝ) := (1 - x ^ 2) ^ s
private def size (p : ℂ[X]) (x : ℝ) := ‖p.eval (x : ℂ)‖
private def K (n : ℕ) (s : ℝ) : ℝ := (n + 2 * s) ^ (n + 2 * s) / ((n + s) ^ (n + s) * (4 * s) ^ s)

private lemma peak_data (f : ℝ → ℝ) (h : Continuous f) :
    (∃ x ∈ IccOne, f x = peak f) ∧ ∀ x ∈ IccOne, f x ≤ peak f := by
  obtain ⟨x, hx, top⟩ := isCompact_Icc.exists_isMaxOn
    (show IccOne.Nonempty from ⟨0, by constructor <;> norm_num⟩) h.continuousOn
  have best : IsGreatest (f '' IccOne) (f x) :=
    ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact top hy⟩
  change (∃ _, _ ) ∧ _; rw [peak, best.csSup_eq]; exact ⟨⟨x, hx, rfl⟩, fun _ hy ↦ top hy⟩

private lemma factor {z : ℂ} (hz : 1 ≤ ‖z‖) {a t : ℝ} (ha : 0 < a) (ha' : a < 1)
    (ht : a < t) (ht' : t ≤ 1) :
    ‖(t : ℂ) - z‖ ≤ ((1 + t) / (1 + a)) * ‖(a : ℂ) - z‖ ∧
      (‖(t : ℂ) - z‖ = ((1 + t) / (1 + a)) * ‖(a : ℂ) - z‖ → z = -1) := by
  have pos : 0 < 1 + a := by linarith
  have coef : 0 < 1 - a * t := by nlinarith [mul_le_mul_of_nonneg_left ht' ha.le]
  have id : ((1 + t) * ‖(a : ℂ) - z‖) ^ 2 - ((1 + a) * ‖(t : ℂ) - z‖) ^ 2 =
      (t - a) * ((1 - a * t) * ‖z + 1‖ ^ 2 + (1 + a) * (1 + t) * (‖z‖ ^ 2 - 1)) := by
    simp only [mul_pow, Complex.sq_norm, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im,
      add_re, add_im, one_re, one_im]; ring
  have rest : 0 ≤ (1 + a) * (1 + t) * (‖z‖ ^ 2 - 1) := by
    apply mul_nonneg (mul_nonneg pos.le (by linarith)); nlinarith [sq_nonneg (‖z‖ - 1)]
  have cmp := mul_nonneg (sub_nonneg.mpr ht.le)
    (add_nonneg (mul_nonneg coef.le (sq_nonneg ‖z + 1‖)) rest)
  rw [← id, sub_nonneg] at cmp
  have weak := (sq_le_sq₀ (mul_nonneg pos.le (norm_nonneg _))
    (mul_nonneg (by linarith) (norm_nonneg _))).mp cmp
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ pos]; linarith
  · intro eq; rw [div_mul_eq_mul_div, eq_div_iff pos.ne'] at eq
    have h0 : (1 - a * t) * ‖z + 1‖ ^ 2 + (1 + a) * (1 + t) * (‖z‖ ^ 2 - 1) = 0 := by
      have e := id.symm
      rw [mul_comm (1 + a) ‖(t : ℂ) - z‖, eq, sub_self] at e
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ht.ne')
    have sq : ‖z + 1‖ ^ 2 = 0 := by
      by_contra! h; have := mul_pos coef (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h)); linarith
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (by simpa using sq))

-- Positivity on the comparison side propagates equality of products to every occurrence.
private lemma all_factors (m : Multiset ℂ) (f g : ℂ → ℝ)
    (ok : ∀ z ∈ m, 0 ≤ f z ∧ f z ≤ g z ∧ 0 < g z) :
    0 < (m.map g).prod ∧ (m.map f).prod ≤ (m.map g).prod ∧
      ((m.map f).prod = (m.map g).prod → ∀ z ∈ m, f z = g z) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons r m ih =>
    have ⟨fr, wr, gr⟩ := ok r (Multiset.mem_cons_self ..)
    have ⟨pg, le, rig⟩ := ih (fun z hz ↦ ok z (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have chain := (mul_le_mul_of_nonneg_left le fr).trans (mul_le_mul_of_nonneg_right wr pg.le)
    refine ⟨mul_pos gr pg, chain, fun eq ↦ ?_⟩
    have pr : f r = g r := by
      apply wr.eq_of_not_lt; intro strict
      exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_left le fr)
        (mul_lt_mul_of_pos_right strict pg)).ne eq
    rw [pr] at eq
    intro z hz; rcases Multiset.mem_cons.mp hz with rfl | h
    · exact pr
    · exact rig (mul_left_cancel₀ gr.ne' eq) z h

private lemma roots_compare (p : ℂ[X]) (free : ∀ z : ℂ, ‖z‖ < 1 → p.eval z ≠ 0)
    {a t : ℝ} (ha : 0 < a) (ha' : a < 1) (ht : a < t) (ht' : t ≤ 1) :
    let r := (1 + t) / (1 + a)
    size p t ≤ r ^ p.natDegree * size p a ∧
      (size p t = r ^ p.natDegree * size p a → p = C p.leadingCoeff * (1 + X) ^ p.natDegree) := by
  classical
  let r := (1 + t) / (1 + a); have rp : 0 < r := div_pos (by linarith) (by linarith)
  let f (z : ℂ) := ‖(t : ℂ) - z‖; let g (z : ℂ) := r * ‖(a : ℂ) - z‖
  have outside (z : ℂ) (h : z ∈ p.roots) : 1 ≤ ‖z‖ := le_of_not_gt fun bad ↦
    free z bad (isRoot_of_mem_roots h).eq_zero
  have ok (z : ℂ) (hz : z ∈ p.roots) : 0 ≤ f z ∧ f z ≤ g z ∧ 0 < g z := by
    have nz : (a : ℂ) ≠ z := by
      intro e; have h := outside z hz
      rw [← e, norm_real, Real.norm_eq_abs, abs_of_pos ha] at h; linarith
    exact ⟨norm_nonneg _, (factor (outside z hz) ha ha' ht ht').1,
      mul_pos rp (norm_pos_iff.mpr (sub_ne_zero.mpr nz))⟩
  have pn : p ≠ 0 := by intro h; have := free 0 (by norm_num); simp [h] at this
  have lc := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr pn)
  have ⟨_, le, rig⟩ := all_factors p.roots f g ok
  have val (x : ℝ) : size p x = ‖p.leadingCoeff‖ * (p.roots.map fun z ↦ ‖(x : ℂ) - z‖).prod := by
    rw [size, (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul]; congr 1
    generalize p.roots = m; induction m using Multiset.induction_on with
    | empty => simp
    | cons z m ih => simp [ih]
  have G : (p.roots.map g).prod = r ^ p.natDegree * (p.roots.map fun z ↦ ‖(a : ℂ) - z‖).prod := by
    rw [(IsAlgClosed.splits p).natDegree_eq_card_roots]; simp [g, Multiset.prod_map_mul]
  have eq : r ^ p.natDegree * size p a = ‖p.leadingCoeff‖ * (p.roots.map g).prod := by
    rw [G, val]; ring
  change size p t ≤ _ ∧ (size p t = _ → _); rw [eq, val]
  refine ⟨mul_le_mul_of_nonneg_left le lc.le, fun h ↦ ?_⟩
  have same := rig (mul_left_cancel₀ lc.ne' h)
  have roots : p.roots = Multiset.replicate p.natDegree (-1) := by
    rw [(IsAlgClosed.splits p).natDegree_eq_card_roots]; apply Multiset.eq_replicate_of_mem
    exact fun z hz ↦ (factor (outside z hz) ha ha' ht ht').2 (same z hz)
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots, roots]
  simp [add_comm]

private def center (n : ℕ) (s : ℝ) := n / (n + 2 * s)
private def model (n : ℕ) (s x : ℝ) := weight s x * (1 + x) ^ n

private lemma center_mem {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs : 0 < s) : center n s ∈ Ioo 0 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  exact ⟨div_pos hn' (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

private lemma model_form (n : ℕ) {s x : ℝ} (hs : 0 < s) (hx : x ∈ IccOne) :
    model n s x = (1 - x) ^ s * (1 + x) ^ ((n : ℝ) + s) := by
  have lo : 0 ≤ 1 + x := by linarith [hx.1]
  have hi : 0 ≤ 1 - x := by linarith [hx.2]
  rw [model, weight, show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, Real.mul_rpow hi lo,
    Real.rpow_add_of_nonneg lo (Nat.cast_nonneg n) hs.le, Real.rpow_natCast]; ring

private lemma model_max {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs : 0 < s) {x : ℝ} (hx : x ∈ IccOne) :
    model n s x ≤ model n s (center n s) := by
  let a := center n s; let d : ℝ := n + 2 * s; let b : ℝ := n + s
  have dp : 0 < d := by dsimp [d]; positivity
  have bp : 0 < b := by dsimp [b]; positivity
  have am : a ∈ Ioo 0 1 := center_mem hn hs
  have lm : 0 < 1 - a := sub_pos.mpr am.2
  have lp : 0 < 1 + a := by linarith [am.1]
  have lx : 0 ≤ 1 - x := by linarith [hx.2]
  have rx : 0 ≤ 1 + x := by linarith [hx.1]
  have sm : 1 - a = 2 * s / d := by dsimp [a, center, d]; field_simp; ring
  have sp : 1 + a = 2 * b / d := by dsimp [a, center, b, d]; field_simp; ring
  let u := (1 - x) / (1 - a); let v := (1 + x) / (1 + a)
  have up : 0 ≤ u := div_nonneg lx lm.le; have vp : 0 ≤ v := div_nonneg rx lp.le
  have sum : s / d + b / d = 1 := by
    rw [← add_div, show s + b = d by dsimp [b, d]; ring, div_self dp.ne']
  have lin : s / d * u + b / d * v = 1 := by dsimp [u, v]; rw [sm, sp]; field_simp; ring
  have h := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hs.le dp.le)
    (div_nonneg bp.le dp.le) up vp sum
  rw [lin] at h
  have h' := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg up _) (Real.rpow_nonneg vp _)) h dp.le
  rw [one_rpow, Real.mul_rpow (Real.rpow_nonneg up _) (Real.rpow_nonneg vp _),
    ← Real.rpow_mul up, ← Real.rpow_mul vp, div_mul_cancel₀ _ dp.ne',
    div_mul_cancel₀ _ dp.ne'] at h'
  dsimp [u, v] at h'; rw [Real.div_rpow lx lm.le, Real.div_rpow rx lp.le] at h'
  rw [model_form n hs hx, model_form n hs ⟨by linarith [am.1], am.2.le⟩]
  change _ ≤ (1 - a) ^ s * (1 + a) ^ b
  have hpos := mul_pos (Real.rpow_pos_of_pos lm s) (Real.rpow_pos_of_pos lp b)
  rw [div_mul_div_comm, div_le_one hpos] at h'; exact h'

private lemma constant_eq {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs : 0 < s) :
    K n s = (2 : ℝ) ^ n / model n s (center n s) := by
  let a := center n s; let d : ℝ := n + 2 * s; let b : ℝ := n + s
  have dp : 0 < d := by dsimp [d]; positivity
  have bp : 0 < b := by dsimp [b]; positivity
  have am : a ∈ Ioo 0 1 := center_mem hn hs
  have sm : 1 - a = 2 * s / d := by dsimp [a, center, d]; field_simp; ring
  have sp : 1 + a = 2 * b / d := by dsimp [a, center, b, d]; field_simp; ring
  rw [model_form n hs ⟨by linarith [am.1], am.2.le⟩]
  change d ^ d / (b ^ b * (4 * s) ^ s) = _ / ((1 - a) ^ s * (1 + a) ^ b)
  rw [sm, sp]; apply Real.log_injOn_pos (by change 0 < _; positivity) (by change 0 < _; positivity)
  have four : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_rpow, Real.log_pow, four]
  dsimp [b, d]; ring

private def U (p : ℂ[X]) := peak (size p)
private def W (p : ℂ[X]) (s : ℝ) := peak (fun x ↦ weight s x * size p x)
private def flipArg (p : ℂ[X]) := p.comp (-X)
private lemma size_cont (p : ℂ[X]) : Continuous (size p) := by unfold size; fun_prop
private lemma weighted_cont (p : ℂ[X]) {s : ℝ} (hs : 0 < s) :
    Continuous (fun x ↦ weight s x * size p x) := by
  apply Continuous.mul _ (size_cont p)
  exact (Real.continuous_rpow_const hs.le).comp (by fun_prop : Continuous (fun x : ℝ ↦ 1 - x ^ 2))
private lemma size_flip (p : ℂ[X]) (x : ℝ) : size (flipArg p) x = size p (-x) := by
  simp [size, flipArg, eval_comp]
private lemma peak_neg (f : ℝ → ℝ) : peak (fun x ↦ f (-x)) = peak f := by
  apply congrArg sSup; ext y; constructor <;> rintro ⟨x, hx, rfl⟩ <;>
    refine ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩ <;> simp
private lemma flip_norms (p : ℂ[X]) (s : ℝ) :
    U (flipArg p) = U p ∧ W (flipArg p) s = W p s := by
  constructor
  · exact (congrArg peak (_root_.funext (size_flip p))).trans (peak_neg _)
  · change peak _ = peak _; rw [← peak_neg (fun x ↦ weight s x * size p x)]
    congr 1; ext x; simp [weight, size_flip]

private lemma half {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) (p : ℂ[X])
    (hd : p.natDegree ≤ n) (free : ∀ z : ℂ, ‖z‖ < 1 → p.eval z ≠ 0)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (att : size p t = U p) :
    U p ≤ K n s * W p s ∧ (U p = K n s * W p s → ∃ c : ℂ, p = C c * (1 + X) ^ n) := by
  let a := center n s; let L := 2 / (1 + a); let B := W p s / weight s a
  have am : a ∈ Ioo 0 1 := center_mem hn.ne' hs
  have a1 : 0 < 1 + a := by linarith [am.1]
  have base : 0 < 1 - a ^ 2 := by nlinarith [mul_pos (sub_pos.mpr am.2) a1]
  have wa : 0 < weight s a := Real.rpow_pos_of_pos base s
  have bnd : ∀ x ∈ IccOne, weight s x * size p x ≤ W p s := (peak_data _ (weighted_cont p hs)).2
  have posA : 0 < size p a :=
    norm_pos_iff.mpr (free _ (by simpa [norm_real, abs_of_pos am.1] using am.2))
  have ba : size p a ≤ B := (le_div_iff₀ wa).mpr (by
    rw [mul_comm]; exact bnd a ⟨by linarith [am.1], am.2.le⟩)
  have bp : 0 < B := posA.trans_le ba
  have lgt : 1 < L := (one_lt_div a1).mpr (by linarith [am.2]); have lp := zero_lt_one.trans lgt
  have ck : K n s * W p s = L ^ n * B := by
    rw [constant_eq hn.ne' hs]
    change 2 ^ n / (weight s a * (1 + a) ^ n) * _ = (2 / (1 + a)) ^ n * (_ / _)
    rw [div_pow]; ring
  rw [← att, ck]
  by_cases small : t ≤ a
  · have mono : weight s a ≤ weight s t := Real.rpow_le_rpow base.le
        (by nlinarith [sq_le_sq₀ lo am.1.le |>.mpr small]) hs.le
    have h : size p t ≤ B := (le_div_iff₀ wa).mpr (calc
      _ ≤ weight s t * size p t := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right mono (norm_nonneg _)
      _ ≤ _ := bnd t ⟨by linarith, hi⟩)
    have strict : B < L ^ n * B := by
      simpa using mul_lt_mul_of_pos_right (one_lt_pow₀ lgt hn.ne') bp
    exact ⟨h.trans strict.le, fun e ↦ ((h.trans_lt strict).ne e).elim⟩
  · let r := (1 + t) / (1 + a); have rt : 1 < r := (one_lt_div a1).mpr (by linarith)
    have rl : r ≤ L := div_le_div_of_nonneg_right (by linarith) a1.le
    have ⟨le, rig⟩ := roots_compare p free am.1 am.2 (lt_of_not_ge small) hi
    change size p t ≤ r ^ p.natDegree * size p a at le
    have mid := mul_le_mul_of_nonneg_left ba (pow_nonneg (zero_lt_one.trans rt).le p.natDegree)
    have expo := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rt.le hd) bp.le
    have last := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_lt_one.trans rt).le rl n) bp.le
    refine ⟨le.trans (mid.trans (expo.trans last)), fun e ↦ ?_⟩
    have shape := rig (le.antisymm ((mid.trans (expo.trans last)).trans e.ge))
    have degree : p.natDegree = n := by
      apply hd.eq_of_not_lt; intro bad
      have st := mul_lt_mul_of_pos_right (pow_lt_pow_right₀ rt bad) bp
      exact ((le.trans mid).trans_lt (st.trans_le last)).ne e
    exact ⟨_, by rwa [degree] at shape⟩

private lemma sharp_plus (n : ℕ) (hn : 0 < n) {s : ℝ} (hs : 0 < s) (c : ℂ) :
    K n s * W (C c * (1 + X) ^ n) s ≤ U (C c * (1 + X) ^ n) := by
  let p : ℂ[X] := C c * (1 + X) ^ n; let a := center n s
  have am : a ∈ Ioo 0 1 := center_mem hn.ne' hs
  have den : 0 < model n s a := by
    rw [model_form n hs ⟨by linarith [am.1], am.2.le⟩]
    exact mul_pos (Real.rpow_pos_of_pos (by linarith [am.2]) _)
      (Real.rpow_pos_of_pos (by linarith [am.1]) _)
  have eval (x : ℝ) (hx : x ∈ IccOne) : size p x = ‖c‖ * (1 + x) ^ n := by
    have v : ‖1 + (x : ℂ)‖ = 1 + x := by
      rw [← ofReal_one, ← ofReal_add, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hx.1])]
    simp only [size, p, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X, norm_mul,
      norm_pow, v]
  obtain ⟨x, hx, h⟩ := (peak_data _ (weighted_cont p hs)).1
  change weight s x * size p x = W p s at h
  have bound : W p s ≤ ‖c‖ * model n s a := by
    rw [← h, eval _ hx]; calc
      _ = ‖c‖ * model n s x := by rw [model]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (model_max hn.ne' hs hx) (norm_nonneg _)
  have endpt := (peak_data (size p) (size_cont p)).2 1
    (show (1 : ℝ) ∈ IccOne by constructor <;> norm_num)
  rw [eval 1 (by constructor <;> norm_num)] at endpt; norm_num at endpt
  change K n s * W p s ≤ U p; rw [constant_eq hn.ne' hs]; change (2 : ℝ) ^ n / model n s a * _ ≤ _
  calc
    _ ≤ (2 : ℝ) ^ n / model n s a * (‖c‖ * model n s a) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = ‖c‖ * 2 ^ n := by field_simp
    _ ≤ _ := endpt

private lemma flip_plus (c : ℂ) (n : ℕ) : flipArg (C c * (1 + X) ^ n) = C c * (1 - X) ^ n := by
  simp [flipArg, mul_comp, pow_comp, add_comp, sub_eq_add_neg]
private lemma twice (p : ℂ[X]) : flipArg (flipArg p) = p := by simp [flipArg, comp_assoc]

end Revesz
open Revesz in
/-- **Révész's sharp weighted Schur inequality.** Let $n\ge1$, $\alpha>0$, and let $p$ be a
complex polynomial of degree at most $n$ having no zeros in the open unit disk. With both
supremum norms taken on $[-1,1]$, one has
$\|p\|_\infty\le K\|(1-x^2)^\alpha p(x)\|_\infty$, where
$K=(n+2\alpha)^{n+2\alpha}/((n+\alpha)^{n+\alpha}(4\alpha)^\alpha)$.
Equality holds exactly for the polynomials $c(1+x)^n$ and $c(1-x)^n$.

Source: Sz. Gy. Révész, *Schur-type inequalities for complex polynomials with no zeros in the unit
disk*, Journal of Inequalities and Applications 2007, article 90526,
[DOI](https://doi.org/10.1155/2007/90526), read in
[arXiv:math/0703350v1](https://arxiv.org/pdf/math/0703350v1), §2, Theorem C, (10), p. 3 (the real
case, attributed to Erdélyi and Szabados); §3, Corollary 2, p. 4 (complex coefficients and the
equality cases); §4, Lemma 3, (12), pp. 4–5, and (14)–(20), pp. 5–6. -/
theorem revesz_weighted_schur (n : ℕ) (hn : 0 < n) (α : ℝ) (hα : 0 < α) (p : ℂ[X])
    (hd : p.natDegree ≤ n) (free : ∀ z : ℂ, ‖z‖ < 1 → p.eval z ≠ 0) :
    let U := sSup ((fun x : ℝ ↦ ‖p.eval (x : ℂ)‖) '' Icc (-1) 1)
    let W := sSup ((fun x : ℝ ↦ (1 - x ^ 2) ^ α * ‖p.eval (x : ℂ)‖) '' Icc (-1) 1)
    let K := ((n : ℝ) + 2 * α) ^ ((n : ℝ) + 2 * α) / (((n : ℝ) + α) ^ ((n : ℝ) + α) * (4 * α) ^ α)
    U ≤ K * W ∧ (U = K * W ↔ ∃ c : ℂ, p = C c * (1 + X) ^ n ∨ p = C c * (1 - X) ^ n) := by
  change U p ≤ K n α * W p α ∧ (U p = K n α * W p α ↔ _)
  obtain ⟨x, hx, att⟩ := (peak_data (size p) (size_cont p)).1
  change size p x = U p at att
  obtain ⟨uf, wf⟩ := flip_norms p α
  have upper : U p ≤ K n α * W p α ∧
      (U p = K n α * W p α → ∃ c : ℂ, p = C c * (1 + X) ^ n ∨ p = C c * (1 - X) ^ n) := by
    by_cases pos : 0 ≤ x
    · obtain ⟨le, rig⟩ := half hn hα p hd free pos hx.2 att
      exact ⟨le, fun eq ↦ (rig eq).imp fun _ e ↦ Or.inl e⟩
    · have hd' : (flipArg p).natDegree ≤ n := by simpa [flipArg, natDegree_comp] using hd
      have free' (z : ℂ) (hz : ‖z‖ < 1) : (flipArg p).eval z ≠ 0 := by
        simpa [flipArg, eval_comp] using free (-z) (by simpa using hz)
      have att' : size (flipArg p) (-x) = U (flipArg p) := by simpa [size_flip, uf] using att
      have ⟨le, rig⟩ := half hn hα _ hd' free' (by linarith : 0 ≤ -x) (by linarith [hx.1]) att'
      rw [uf, wf] at le rig
      refine ⟨le, fun e ↦ ?_⟩; obtain ⟨c, h⟩ := rig e
      exact ⟨c, Or.inr (by rw [← twice p, h, flip_plus])⟩
  refine ⟨upper.1, upper.2, ?_⟩; rintro ⟨c, h | h⟩
  · exact upper.1.antisymm (h ▸ sharp_plus n hn hα c)
  · have e := sharp_plus n hn hα c
    have ⟨u, w⟩ := flip_norms (C c * (1 + X) ^ n) α
    rw [← u, ← w, flip_plus] at e
    exact upper.1.antisymm (h ▸ e)

end Polynomial

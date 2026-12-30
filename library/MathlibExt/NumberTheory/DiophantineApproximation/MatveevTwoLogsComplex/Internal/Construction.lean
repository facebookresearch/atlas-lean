/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex.Internal.Certificate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import MathlibExt.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex.Internal.Grid
import MathlibExt.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex.Internal.Newton
import MathlibExt.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex.Internal.Taylor
import MathlibExt.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex.Internal.ZeroEstimate

/-!
# The interpolation determinant

The construction of a `Minor` from the data of the case `Hard`, which shows that this case does not
occur (`extract`).
-/

noncomputable section

namespace MatveevTwoLogsComplex.Internal
open Height Height.AdmissibleAbsValues Real Module
variable {K : Type*} [Field K] [NumberField K]

namespace Construction.Data
open Finset Matrix
private def binProd {m : ℕ} (u : Fin m → ℕ) (v : Fin m → ℂ) := ∏ t, (Newton.B (u t)).eval (v t)

variable {ι : Type}

private def rowsOf (A : Matrix ι ι ℂ) (h : ι → Prop) : Submodule ℂ (ι → ℂ) :=
  Submodule.span ℂ {v | ∃ i, h i ∧ v = A i}

private lemma row_mem (A : Matrix ι ι ℂ) {h : ι → Prop} (i : ι) (hi : h i) : A i ∈ rowsOf A h :=
  Submodule.subset_span ⟨i,hi,rfl⟩

private lemma combine [Fintype ι] (A : Matrix ι ι ℂ) (h : ι → Prop) {v : ι → ℂ}
    (hv : v ∈ rowsOf A h) :
    ∃ c : ι → ℂ, (∀ i, ¬h i → c i = 0) ∧ ∀ j, ∑ i, c i * A i j = v j := by
  classical
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,hi,rfl⟩ := hv
    refine ⟨fun r => if r = i then 1 else 0,?_,?_⟩
    · intro r hr; exact ite_eq_right (by rintro rfl; contradiction)
    · intro j; simp
  | zero => exact ⟨0,by simp,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c,hc,hca⟩ := ha
    obtain ⟨d,hd,hdb⟩ := hb
    exact ⟨c+d, fun i hi => by simp [hc i hi,hd i hi],
      fun j => by simp [add_mul,sum_add_distrib,hca,hdb]⟩
  | smul a b _ hb =>
    obtain ⟨d,hd,hdb⟩ := hb
    refine ⟨a • d,fun i hi => by simp [hd i hi],?_⟩
    intro j; simp [mul_assoc,← mul_sum,hdb]

private lemma pass_rank [Fintype ι] [DecidableEq ι] (A P : Matrix ι ι ℂ) (hp : P.det ≠ 0)
    (h : ∀ i, P i ∈ rowsOf A (fun _ => True)) : A.det ≠ 0 := by
  choose c hc he using fun i => combine _ _ (h i)
  have heq : P = Matrix.of c * A := by ext i j; exact (he i j).symm
  rw [heq,det_mul] at hp
  exact right_ne_zero_of_mul hp

private lemma shear [Fintype ι] [DecidableEq ι] (A P : Matrix ι ι ℂ) (r : ι → ℕ)
    (h : ∀ i, P i - A i ∈ rowsOf A (fun j => r j < r i)) : P.det = A.det := by
  choose c hc he using fun i => combine _ _ (h i)
  let M : Matrix ι ι ℂ := 1 + Matrix.of c
  have heq : P = M * A := by
    unfold M; rw [add_mul,one_mul]
    ext i j
    exact (add_eq_of_eq_sub' (he i j)).symm
  let r' (i : ι) : ℕᵒᵈ := OrderDual.toDual (r i)
  have ht : M.BlockTriangular r' := by
    intro i j hij
    change r i < r j at hij
    have hne : i ≠ j := by intro hh; subst j; exact lt_irrefl _ hij
    simp [M, hne,hc i j hij.not_gt]
  have hblock (a : ℕᵒᵈ) : M.toSquareBlock r' a = 1 := by
    ext i j
    have hu : ¬r j.val < r i.val := by
      change ¬ r' i.val < r' j.val
      rw [i.property,j.property]; exact lt_irrefl _
    change M i.val j.val = _
    simp [M, Matrix.one_apply,hc i.val j.val hu,Subtype.ext_iff]
  rw [heq,det_mul,ht.det]
  simp [hblock]

variable {m : ℕ}

private def raise (u : Fin m → ℕ) (i : Fin m) (j : Fin m) := if j = i then u j + 1 else u j

private lemma raise_size (u : Fin m → ℕ) (i : Fin m) : ∑ j, raise u i j = (∑ j, u j)+1 := by
  simp [raise,show ∀ j, (if j = i then u j + 1 else u j) = u j + if j = i then 1 else 0 from
    fun j => by by_cases h : j = i <;> simp [h],sum_add_distrib]

private lemma raise_rec (u : Fin m → ℕ) (i : Fin m) (v : Fin m → ℂ) :
    binProd u v * v i = (u i + 1 : ℂ) * binProd (raise u i) v + (u i:ℂ) * binProd u v := by
  have h := congrArg (Polynomial.eval (v i)) (Newton.step (u i) Polynomial.X)
  simp only [Polynomial.comp_X,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,
    Polynomial.eval_X] at h
  unfold binProd
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ
    (fun t => (Newton.B (raise u i t)).eval (v t)) (mem_univ i)]
  have he : ∏ t ∈ univ.erase i, (Newton.B (raise u i t)).eval (v t) =
      ∏ t ∈ univ.erase i, (Newton.B (u t)).eval (v t) := by
    apply prod_congr rfl; intro t ht; rw [raise,ite_eq_right (mem_erase.mp ht).1]
  rw [he,show raise u i i = u i + 1 by simp [raise]]
  linear_combination -(∏ t ∈ univ.erase i, (Newton.B (u t)).eval (v t)) * h

variable {U : ι → Fin m → ℂ} {W : Submodule ℂ (ι → ℂ)} {t : ℕ} {F : ι → ℂ}

private def closed (U : ι → Fin m → ℂ) (W : Submodule ℂ (ι → ℂ)) (t : ℕ) (F : ι → ℂ) :=
  ∀ u : Fin m → ℕ, (∑ j, u j) ≤ t → (fun j => binProd u (U j) * F j) ∈ W

private lemma closed.mono (h : closed U W t F) {s : ℕ} (hs : s ≤ t) : closed U W s F :=
  fun u hu => h u (hu.trans hs)

private lemma closed.mem (h : closed U W t F) : F ∈ W := by
  simpa [binProd,Newton.B_zero] using h (fun _ => 0) (by simp)

private lemma closed.var (h : closed U W (t + 1) F) (i : Fin m) :
    closed U W t (fun j => U j i * F j) := by
  intro u hu
  have h1 := h (raise u i) (by rw [raise_size]; omega)
  have h2 := h u (by omega)
  convert W.add_mem (W.smul_mem (u i + 1:ℂ) h1) (W.smul_mem (u i:ℂ) h2) using 1
  funext j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [← mul_assoc,raise_rec];ring

private lemma closed.affine (h : closed U W (t + 1) F) {g : ι → ℂ}
    (L : (Fin m → ℂ) →ₗ[ℂ] ℂ) (c : ℂ) (he : ∀ j, g j = L (U j) + c) :
    closed U W t (fun j => g j * F j) := by
  have hu (x : Fin m → ℂ) : L x = ∑ i, L (Pi.single i 1) * x i := by
    have hh : ∑ i, x i • (Pi.single i 1 : Fin m → ℂ) = x := by
      funext l; simp [Finset.sum_apply,Pi.single_apply]
    conv => lhs; rw [← hh,map_sum]
    simp [mul_comm]
  intro u hq
  have hx := W.sum_mem (t := univ) (fun i _ => W.smul_mem (L (Pi.single i 1)) (h.var i u hq))
  convert W.add_mem hx (W.smul_mem c (h u (by omega))) using 1
  funext j
  simp only [he]
  rw [hu (U j)]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,add_mul,mul_add,sum_mul,
    mul_sum]
  congr 1
  · apply sum_congr rfl; intros; ring
  · ring

private lemma closed.pow (n : ℕ) (h : closed U W (t + n) F) {g : ι → ℂ} (L : (Fin m → ℂ) →ₗ[ℂ] ℂ)
    (c : ℂ) (he : ∀ j, g j = L (U j) + c) : closed U W t (fun j => (g j)^n * F j) := by
  induction n generalizing t with
  | zero => simpa using h
  | succ n ih =>
    have h' : closed U W (t+1+n) F := by rwa [show t+1+n=t+(n+1) by omega]
    simpa only [pow_succ',mul_assoc] using (ih h').affine L c he

private lemma closed.powers (u : Fin m → ℕ) (I : Finset (Fin m))
    (h : closed U W (t + ∑ i ∈ I, u i) F)
    (g : ι → Fin m → ℂ) (c : Fin m → ℂ) (he : ∀ j i, g j i = U j i + c i) :
    closed U W t (fun j => (∏ i ∈ I, g j i ^ u i) * F j) := by
  induction I using Finset.induction_on generalizing t with
  | empty => simpa using h
  | @insert i I hi ih =>
    rw [sum_insert hi,← add_assoc] at h
    simpa only [prod_insert hi,mul_assoc] using (ih h).pow (t := t) (u i) (LinearMap.proj i)
      (c i) (g := fun j => g j i) (fun j => he j i)

end Construction.Data

namespace Construction
open Grid Finset

private abbrev Multi (m T : ℕ) := {d : Option (Option (Fin m)) → Fin T // ∑ i, (d i).val = T-1}
private abbrev Row (m S T : ℕ) := Fin S × Multi m T
variable {m S T : ℕ}

private lemma twice_gain {ι γ : Type} [Fintype ι] [Fintype γ] [DecidableEq γ] (group : ι → γ) :
    orderGain group * 2 = ∑ i, (#{j | group j = group i} - 1) := by
  unfold orderGain
  rw [sum_mul, ← sum_fiberwise univ group (fun i => #{j | group j = group i} - 1)]
  apply sum_congr rfl
  intro u _
  rw [sum_range_id_mul_two, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

private abbrev Coords (m : ℕ) := Option (Option (Fin m))
private def stat (i : Row m S T) (l : Coords m) := (i.2.val l).val

private def permRow (j l : Coords m) : Equiv.Perm (Row m S T) :=
  let r (i : Row m S T) : Row m S T := (i.1,⟨i.2.val ∘ Equiv.swap j l, by
    change ∑ a, stat i (Equiv.swap j l a) = T-1
    rw [Equiv.sum_comp]; exact i.2.property⟩)
  have hr : Function.Involutive r := by
    intro i; refine Prod.ext rfl ?_; apply Subtype.ext; ext; simp [r]
  ⟨r,r,hr,hr⟩

private lemma stat_total (j : Coords m) :
    (m+2) * ∑ i : Row m S T, stat i j = Fintype.card (Row m S T) * (T-1) := by
  have he (l : Coords m) : ∑ i : Row m S T, stat i j = ∑ i : Row m S T, stat i l := by
    rw [← Equiv.sum_comp (permRow j l) (fun i : Row m S T => stat i j)]
    apply sum_congr rfl; intro i _
    change stat i (Equiv.swap j l j) = stat i l
    rw [Equiv.swap_apply_left]
  calc
    _ = ∑ _ : Coords m, ∑ i : Row m S T, stat i j := by simp [Coords,add_assoc]
    _ = ∑ l : Coords m, ∑ i : Row m S T, stat i l := sum_congr rfl (fun l _ => he l)
    _ = ∑ _ : Row m S T, (T-1) := by
      rw [sum_comm]; exact sum_congr rfl (fun i _ => i.2.property)
    _ = _ := by simp

private def label (i : Row m S T) (j : Fin m) : Fin T := i.2.val (some (some j))

private def freeCount (i : Row m S T) := stat i none + stat i (some none)

private lemma free_sum (i : Row m S T) : freeCount i + ∑ j, (label i j).val = T-1 := by
  have h := i.2.property
  rw [Fintype.sum_option, Fintype.sum_option, ← add_assoc] at h
  exact h

private def redistribute (i : Row m S T) (a : Fin S × Fin (freeCount i + 1)) : Row m S T := by
  have hT := (i.2.val none).isLt
  have ha := a.2.isLt
  have hi := free_sum i
  let v : Coords m → Fin T := fun j => match j with
    | none => ⟨freeCount i - a.2.val,by omega⟩
    | some none => ⟨a.2.val,by omega⟩
    | some (some j) => label i j
  refine (a.1,⟨v,?_⟩)
  rw [Fintype.sum_option, Fintype.sum_option]
  change freeCount i - a.2.val + (a.2.val + ∑ j, (label i j).val) = T-1
  omega

private lemma label_size (u : Fin m → Fin T) : #{i : Row m S T | label i = u} ≤ S*T := by
  let H := univ.filter (fun i : Row m S T => label i = u)
  let f (i : H) := (i.val.1,i.val.2.val (some none))
  have hi : Function.Injective f := by
    intro a b h
    have he : label a.val = label b.val :=
      (mem_filter.mp a.property).2.trans (mem_filter.mp b.property).2.symm
    have h2 : a.val.2.val (some none) = b.val.2.val (some none) := congrArg Prod.snd h
    apply Subtype.ext
    refine Prod.ext (show a.val.1 = b.val.1 from congrArg (fun x : Fin S × Fin T => x.1) h) ?_
    apply Subtype.ext; funext j
    rcases j with _|(_|j)
    · have ha := free_sum a.val
      have hb := free_sum b.val
      rw [he] at ha
      unfold freeCount stat at ha hb
      rw [h2] at ha
      exact Fin.ext (by omega)
    · exact h2
    · exact congrFun he j
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective f hi

private lemma label_large (i : Row m S T) :
    S*(freeCount i + 1) ≤ #{a : Row m S T | label a = label i} := by
  let H := univ.filter (fun a : Row m S T => label a = label i)
  let f (a : Fin S × Fin (freeCount i + 1)) : H :=
    ⟨redistribute i a,mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Prod.ext (congrArg (fun t : H => t.val.1) h)
      (Fin.ext (congrArg (fun t : H => stat t.val (some none)) h))
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

private lemma gain_bound (hm : m ≤ 2) (hs : 0 < S) :
    Fintype.card (Row m S T) * S * (T-1) ≤ 4 * orderGain (label (m := m) (S := S) (T := T)) := by
  let N := Fintype.card (Row m S T)
  have ht (l : Coords m) : N * (T-1) ≤ 4 * ∑ i : Row m S T, stat i l := by
    rw [show N * _ = _ from (stat_total (S := S) (T := T) l).symm]
    exact Nat.mul_le_mul_right _ (by omega)
  have hsum :
      S * ∑ i : Row m S T, freeCount i ≤ orderGain (label (m := m) (S := S) (T := T)) * 2 := by
    rw [twice_gain,mul_sum]
    apply sum_le_sum
    intro i _
    have h := label_large i
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  unfold freeCount at hsum
  rw [sum_add_distrib] at hsum
  change N * _ * _ ≤ _
  nlinarith only [Nat.mul_le_mul_left S (ht none), Nat.mul_le_mul_left S (ht (some none)),hsum]

private lemma row_count : Fintype.card (Row m S T) ≤ S*T^(m+2) := by
  have hh := Fintype.card_le_of_injective (fun x : Multi m T => x.val) Subtype.val_injective
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_option,
    Fintype.card_fin] at hh
  rw [Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_le_mul_left S hh

open Real
private lemma log6_lb : (1.75:ℝ) ≤ log 6 := by
  have hh : exp 7 ≤ 6^4 := by
    rw [show (7:ℝ) = (7:ℕ) * 1 by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 2.72 by linarith [exp_one_lt_d9]) 7).trans
      (by norm_num)
  have he := log_le_log (exp_pos _) hh
  rw [log_exp,log_pow] at he
  push_cast at he; linarith

private lemma logT {t : ℝ} (ht : 100000000 ≤ t) : log t ≤ 0.0002 * t := by
  have h := log_le_self (by positivity : 0 ≤ t/10000)
  rw [log_div (by positivity) (by norm_num)] at h
  linarith [log_le_self (by norm_num : (0:ℝ) ≤ 10000)]

private lemma overhead {N : ℕ} {t s D : ℝ} (hd : 1 ≤ D) (hs : D ≤ s) (ht : 100000000 * D ≤ t)
    (hn : 0 < N) (hn' : (N : ℝ) ≤ s * t ^ 4) :
    D * log N.factorial + N * (log (s*t + 1) + log 3) ≤ 0.002 * N * s * t := by
  have ht' : 100000000 ≤ t := by linarith
  have hs' : 1 ≤ s := by linarith
  have hf : log N.factorial ≤ N * (log s + 4 * log t) := by
    have h0 := log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos N))
      (show (N.factorial:ℝ) ≤ (N:ℝ)^N by exact_mod_cast Nat.factorial_le_pow N)
    rw [log_pow] at h0
    have h1 := log_le_log (Nat.cast_pos.mpr hn) hn'
    rw [log_mul (by positivity) (by positivity), log_pow] at h1
    push_cast at h1
    exact h0.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hL : log (s*t + 1) ≤ log 2 + log s + log t := by
    have h1 : 1 ≤ s*t := one_le_mul_of_one_le_of_one_le hs' (by linarith)
    have hh := log_le_log (by positivity : 0 < s*t+1) (show s*t+1 ≤ 2*s*t by linarith)
    rwa [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hh
  have hl := logT ht'
  have h2 := mul_le_mul_of_nonneg_left hl (show 0 ≤ D by positivity)
  have h3 : D * log s ≤ D * s :=
    mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity)
  have hcost : D * (log s + 4 * log t) + (log (s*t+1) + log 3) ≤ 0.002 * s*t := by
    linarith only [h2,h3,hl,hL,log_two_lt_d9,log_le_self (by norm_num : (0:ℝ) ≤ 3),
      log_le_self (by positivity : 0 ≤ s),mul_le_mul_of_nonneg_right ht (show 0 ≤ s by positivity),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ t by positivity),
      le_mul_of_one_le_left (show 0 ≤ t by positivity) hs',
      le_mul_of_one_le_left (show 0 ≤ s by positivity) hd,ht']
  linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ D by positivity),
    mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg N)]

-- Exact real-valued budget for the compression theorem.
private lemma budget_bound {N g : ℕ} {s t D H C R W : ℝ} (hd : 1 ≤ D) (hh : 1 ≤ H)
    (hs : 90 * D * H ≤ s) (ht : 100000000 * D ≤ t) (hn : 0 < N) (hn' : (N : ℝ) ≤ s * t ^ 4)
    (hg : N * s * (t - 1) ≤ 4 * (g : ℝ)) (hc : C ≤ 4.2 * t * H + 0.15 * s * t / D)
    (hr : R ≤ C + 0.195 * s * t + log 3) (hw : W ≤ 0.04 * N * s * t) :
    D * (log N.factorial + N * C) + W + N * (log (s*t+1) + R - C) < g * log 6 := by
  have hds : D ≤ s := by nlinarith [le_mul_of_one_le_right (show 0 ≤ D by positivity) hh]
  have h0 := overhead hd hds ht hn hn'
  have ht' : 100000000 ≤ t := by linarith
  have hs' : 0 < s := by linarith
  have h1 : D*C ≤ 0.197*s*t := by
    have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ D by positivity)
    rw [mul_add,mul_div_cancel₀ _ (by positivity : D ≠ 0)] at h
    linarith only [h,mul_le_mul_of_nonneg_right hs (show 0 ≤ t by positivity),
      show 0 < s*t by positivity]
  have h2 : 0.436 * N * s * t < g * log 6 := by
    have hL := mul_le_mul_of_nonneg_left log6_lb (Nat.cast_nonneg g)
    linarith only [hL,hg,mul_le_mul_of_nonneg_left ht' (show 0 ≤ (N:ℝ)*s by positivity),
      show 0 < (N:ℝ)*s by positivity]
  linarith only [h2,h0,hw,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg N), show 0 < (N:ℝ)*s*t by positivity]

private def index (i : Row m S T) : Rank.Index m := Finsupp.equivFunOnFinite.symm fun j =>
  match j with
  | none => i.1.val
  | some l => (i.2.val (some l)).val

private lemma index_inj : Function.Injective (index (m := m) (S := S) (T := T)) := by
  intro i j h
  have e (l) := DFunLike.congr_fun h l
  have h1 : i.1 = j.1 := Fin.ext (e none)
  have h2 (l) : i.2.val (some l) = j.2.val (some l) := Fin.ext (e (some l))
  apply Prod.ext h1
  apply Subtype.ext
  funext l
  cases l with
  | some k => exact h2 k
  | none =>
    apply Fin.ext
    have hi := i.2.property
    have hj := j.2.property
    rw [Fintype.sum_option] at hi hj
    simp_rw [h2] at hi
    omega

private lemma index_box (ht : 0 < T) (i : Row m S T) :
    index i none < S ∧ index i (some none) + ∑ j, index i (some (some j)) < T := by
  refine ⟨i.1.isLt,?_⟩
  have h := i.2.property
  rw [Fintype.sum_option,Fintype.sum_option] at h
  change (i.2.val (some none)).val + ∑ j, (i.2.val (some (some j))).val < T
  omega

private def costs (A A' : ℝ) : Fin 3 → ℝ := ![A,A',6.29]

private def vecB (a b c : ℤ) : Grid.Z := ![a,b,c]

private def proj0 (a b c : ℤ) (p : Fin 3) (v : Grid.Z) : V 2 := minorMap (vecB a b c) p (liftZ v)

private abbrev dimR (K : Type*) [Field K] [NumberField K] : ℝ := finrank ℚ K
private abbrev scale (K : Type*) [Field K] [NumberField K] := 1 + log (dimR K)
private abbrev htB (B : ℝ) := 1 + log (2 * B)

private structure Data (f : K →+* ℂ) (x y : K) (a b : ℤ) (B A A' E : ℝ) where
  h : Hard f x y a b B A A' E
  c : ℤ
  hc : |(c : ℝ)| ≤ B+1
  branch : ‖(a : ℂ) * Complex.log (f x) + b * Complex.log (f y) + c * (2 * π * Complex.I)‖ ≤
    2 * exp (-E)
  p : Fin 3
  hp : vecB a b c p ≠ 0
  R : Params (dimR K) (scale K) (htB B) (A*A') E
  F : Frame (rect R.T (costs A A')) (proj0 a b c p) R.T (2*R.l+1) R.J

variable {f : K →+* ℂ} {x y : K} {a b : ℤ} {B A A' E : ℝ}

private lemma mincost (h : Hard f x y a b B A A' E) (i) : 0.16 ≤ costs A A' i := by
  have h1 := (max_le_iff.mp h.ax).2
  have h2 := (max_le_iff.mp h.ay).2
  fin_cases i <;> simp [costs] <;> linarith

private lemma init (h : Hard f x y a b B A A' E) : Nonempty (Data f x y a b B A A' E) := by
  have hd : 1 ≤ dimR K := by
    unfold dimR
    exact_mod_cast (show 1 ≤ finrank ℚ K from finrank_pos)
  have hl : 1 ≤ scale K := le_add_of_nonneg_right (log_nonneg hd)
  have hh : 24 + 2 * scale K ≤ htB B := by
    unfold scale htB
    linarith only [large_log hd h.big]
  have hp : 0.0256 ≤ A*A' := by
    have hx := (max_le_iff.mp h.ax).2
    have hy := (max_le_iff.mp h.ay).2
    nlinarith
  have he : E = 920483000000 * dimR K ^ 2 * (A*A') * scale K * htB B := by
    rw [h.e]; unfold scale dimR htB; ring
  obtain ⟨R⟩ := parameters hd hl hh hp he
  have ht : 0 < R.T := Nat.lt_trans (by decide) R.big
  have hv := rect_enough (costs A A') R hd (by linarith) hp (mincost h)
    (by simp [Fin.prod_univ_succ,costs]; ring)
  obtain ⟨c,hc,hbranch⟩ := h.branch
  have hex : ∃ p, vecB a b c p ≠ 0 := by
    by_contra! hg
    have ha : a = 0 := hg 0
    have hb : b = 0 := hg 1
    have hh' := h.htpos
    simp [ha,hb] at hh'
  obtain ⟨p,hp⟩ := hex
  obtain ⟨F⟩ := thin _ (proj0 a b c p) hv
  exact ⟨⟨h,c,hc,hbranch,p,hp,R,F⟩⟩

namespace Data
variable (d : Data f x y a b B A A' E)
private abbrev dim := finrank ℂ d.F.W
private abbrev len := 2 * d.R.l + 1
private abbrev I := Row d.dim d.len d.R.T
private abbrev Col (β : Type) := (Fin 4 → d.F.H) × β

private def U := pick d.F.j (proj0 a b d.c d.p)
private def χ (v : Z) := f (charK x y v)
private def rows {β : Type} (P : β → Polynomial ℂ) : Matrix d.I (d.Col β) ℂ :=
  Matrix.of (Rank.matrixRows index (fun v : d.Col β => ∑ i, d.U (v.1 i))
    (fun v => ∏ i, χ (f := f) (x := x) (y := y) (v.1 i)) (fun v => P v.2))

private theorem row_rank {β : Type} (P : β → Polynomial ℂ)
    (hp : ∀ j ≤ 4 * d.R.J, Polynomial.X ^ j ∈ Submodule.span ℂ (Set.range P)) :
    LinearIndependent ℂ (d.rows P).row := by
  classical
  have ht : 0 < d.R.T := Nat.lt_trans (by decide) d.R.big
  have hs : small (rect d.R.T (costs A A')) (proj0 a b d.c d.p)
      (fun v => f (charK x y v)) d.R.T :=
    fibers (sides d.R.T (costs A A') ht (mincost d.h)) ht d.h.x0 d.h.y0 f d.hp d.h.htpos
  have hm : d.dim ≤ 2 := by simpa [Grid.V] using d.F.W.finrank_le
  have hn (v : Z) : f (charK x y v) ≠ 0 := (map_ne_zero_iff f f.injective).mpr
    (mul_ne_zero (zpow_ne_zero _ d.h.x0) (zpow_ne_zero _ d.h.y0))
  exact Rank.independent hm (show 0 < d.len by unfold len; omega) ht d.R.tj d.F.H d.U
    (fun v => f (charK x y v)) (fun v _ => hn v) d.F.wide (d.F.joint hs)
    index index_inj (index_box ht) P hp

private theorem square {β : Type} [Finite β] (P : β → Polynomial ℂ)
    (hp : ∀ j ≤ 4 * d.R.J, Polynomial.X ^ j ∈ Submodule.span ℂ (Set.range P)) :
    ∃ j : d.I → d.Col β, ((d.rows P).submatrix id j).det ≠ 0 := by
  classical
  exact Grid.select (d.rows P) (d.row_rank P hp)

private lemma side (i : Fin 3) :
    100 * (corner d.R.T (costs A A') i : ℝ) * costs A A' i ≤ d.R.T := by
  have hi := mincost d.h i
  have h := (le_div_iff₀ (show 0 < 100 * costs A A' i by positivity)).mp
    (Nat.floor_le (show 0 ≤ (d.R.T : ℝ) / (100 * costs A A' i) by positivity))
  unfold corner; linarith

private def radius (i : Fin 3) := 2 * corner d.R.T (costs A A') i * d.R.l

private def Zcol {β : Type} (j : d.Col β) : Z := fun i =>
  (∑ l, (j.1 l).val i) - 2 * corner d.R.T (costs A A') i

private def shift (i : d.I) : ℤ := (i.1.val : ℤ) - d.R.l

private lemma shift_bound (i : d.I) : (d.shift i).natAbs ≤ d.R.l := by
  have h := i.1.isLt
  unfold len at h
  unfold shift
  omega

private lemma Zcol_bound {β : Type} (j : d.Col β) (i : Fin 3) :
    (d.Zcol j i).natAbs ≤ 2 * corner d.R.T (costs A A') i := by
  have h (l : Fin 4) := (mem_rect d.R.T (costs A A') _).mp (d.F.sub (j.1 l).property) i
  have h1 : 0 ≤ ∑ l, (j.1 l).val i := sum_nonneg (fun l _ => (h l).1)
  have h2 := sum_le_sum (s := (univ : Finset (Fin 4))) (fun l _ => (h l).2)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h2
  unfold Zcol
  omega

private lemma exponent_bound {β : Type} (j : d.Col β) (i : d.I) (l : Fin 3) :
    (d.Zcol j l * d.shift i).natAbs ≤ d.radius l := by
  rw [Int.natAbs_mul]; exact Nat.mul_le_mul (d.Zcol_bound _ _) (d.shift_bound _)

private def weights (t : d.I × Fin 4) : K := ![x ^ d.radius 0, (x⁻¹) ^ d.radius 0,
      y ^ d.radius 1, (y⁻¹) ^ d.radius 1] t.2

private lemma weight_cost : ∑ i, logHeight₁ (d.weights i) ≤
    0.04 * Fintype.card d.I * d.len * d.R.T := by
  have h1 := (max_le_iff.mp (max_le_iff.mp d.h.ax).1).1
  have h2 := (max_le_iff.mp (max_le_iff.mp d.h.ay).1).1
  have aux (l : Fin 3) (a : K) (ha : logHeight₁ a ≤ costs A A' l) :
      2 * (d.radius l : ℝ) * logHeight₁ a ≤ 0.02 * d.len * d.R.T := by
    have h0 := d.side l
    have hv := (mul_le_mul_of_nonneg_left ha
      (show 0 ≤ 100 * (corner d.R.T (costs A A') l : ℝ) by positivity)).trans h0
    have hm := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) d.R.l)
    unfold len radius
    push_cast
    linarith only [hm,Nat.cast_nonneg (α := ℝ) d.R.T]
  rw [Fintype.sum_prod_type]
  have hx := aux 0 x h1
  have hy := aux 1 y h2
  have hp (i : d.I) : ∑ k, logHeight₁ (d.weights (i,k)) ≤ 0.04 * d.len * d.R.T := by
    simp [weights,Fin.sum_univ_succ,logHeight₁_pow,logHeight₁_inv]
    simp only [len,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hx hy
    linarith only [hx,hy]
  refine (sum_le_sum (fun i _ => hp i)).trans (le_of_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul];ring

omit [NumberField K] in
private lemma local_pow (v : AbsoluteValue K ℝ) (t : K) {n : ℤ} {r : ℕ} (h : n.natAbs ≤ r) :
    v (t^n) ≤ max (v (t^r)) 1 * max (v ((t⁻¹)^r)) 1 := by
  have aux (u : K) (k : ℕ) (hk : k ≤ r) : v (u^k) ≤ max (v (u^r)) 1 := by
    rw [map_pow,map_pow]
    by_cases he : 1 ≤ v u
    · exact (pow_le_pow_right₀ he hk).trans (le_max_left _ _)
    · exact (pow_le_one₀ (v.nonneg _) (le_of_not_ge he)).trans (le_max_right _ _)
  rcases le_total 0 n with hn|hn
  · rw [← show (n.natAbs : ℤ) = n by omega,zpow_natCast]
    exact (aux t _ h).trans (le_mul_of_one_le_right (by positivity) (le_max_right _ _))
  · have he : t ^ n = (t⁻¹)^n.natAbs := by
      rw [← zpow_natCast,show (n.natAbs : ℤ) = -n by omega,inv_zpow,zpow_neg,inv_inv]
    rw [he]
    exact (aux t⁻¹ _ h).trans (le_mul_of_one_le_left (by positivity) (le_max_right _ _))

private lemma local_growth {β : Type} (v : AbsoluteValue K ℝ) (i : d.I) (j : d.Col β) :
    v ((charK x y (d.Zcol j)) ^ d.shift i) ≤ ∏ k, max (v (d.weights (i,k))) 1 := by
  rw [charK,mul_zpow,← zpow_mul,← zpow_mul,map_mul]
  have h := mul_le_mul (local_pow v x (d.exponent_bound j i 0))
    (local_pow v y (d.exponent_bound j i 1)) (v.nonneg _) (by positivity)
  simpa only [weights, Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.prod_empty,Fintype.prod_empty,mul_one,mul_assoc] using h

private lemma arch_int (v : AbsoluteValue K ℝ) (hv : v ∈ archAbsVal) (n : ℤ) :
    v (n:K) = |(n:ℝ)| := by
  obtain ⟨g,rfl⟩ := NumberField.mem_multisetInfinitePlace.mp hv
  change ‖g (n:K)‖ = _
  simp

private lemma length_pos : 0 < d.len := by unfold len;omega
private lemma degree_le : d.dim ≤ 2 := by simpa [Grid.V] using d.F.W.finrank_le
private lemma T_pos : 0 < d.R.T := lt_trans (by decide) d.R.big

private lemma card_pos : 0 < Fintype.card d.I := by
  let q : Coords d.dim → Fin d.R.T := fun i => if i = none then
    ⟨d.R.T-1,by have := d.T_pos; omega⟩ else ⟨0,d.T_pos⟩
  have hq : ∑ i, (q i).val = d.R.T-1 := by simp [q,Fintype.sum_option]
  exact Fintype.card_pos_iff.mpr ⟨⟨⟨0,d.length_pos⟩,q,hq⟩⟩

private def Cst := 4.2 * d.R.T * htB B + 0.15 * d.len * d.R.T / dimR K
private def Rst := d.Cst + 0.195 * d.len * d.R.T + log 3

private lemma costs_ok : dimR K * (log (Fintype.card d.I).factorial + Fintype.card d.I * d.Cst) +
    (∑ i, logHeight₁ (d.weights i)) + Fintype.card d.I *
    (log ((↑(d.len * d.R.T) : ℝ) + 1) + d.Rst - d.Cst) <
      orderGain (label (m := d.dim) (S := d.len) (T := d.R.T)) * log 6 := by
  have hd : 1 ≤ dimR K := by unfold dimR; exact_mod_cast (show 1 ≤ finrank ℚ K from finrank_pos)
  have hl : 1 ≤ scale K := le_add_of_nonneg_right (log_nonneg hd)
  have hh : 1 ≤ htB B := by
    unfold htB; linarith only [large_log hd d.h.big,log_nonneg hd]
  have hp : 0.0256 ≤ A * A' := by
    nlinarith [(max_le_iff.mp d.h.ax).2,(max_le_iff.mp d.h.ay).2]
  have ht : 100000000 * dimR K ≤ d.R.T := by
    have hp' : 0.0256 ≤ scale K * (A*A') := hp.trans (le_mul_of_one_le_left (by positivity) hl)
    linarith only [d.R.tlo,mul_le_mul_of_nonneg_left hp' (show 0 ≤ dimR K by positivity),hd]
  have hn : Fintype.card d.I ≤ d.len * d.R.T ^ 4 := by
    exact row_count.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right d.T_pos (by have := d.degree_le;omega)))
  have hg := gain_bound (T := d.R.T) d.degree_le d.length_pos
  have hg' := Nat.cast_le (α := ℝ) |>.mpr hg
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub d.T_pos,Nat.cast_one,Nat.cast_mul] at hg'
  rw [Nat.cast_mul]
  apply budget_bound hd hh d.R.slo ht d.card_pos _ _ le_rfl le_rfl d.weight_cost
  · exact_mod_cast hn
  · exact_mod_cast hg'

private abbrev L := d.len * d.R.T

private def integralMatrix {β : Type} (col : d.I → d.Col β) (z : d.I → d.I → ℤ) :
    Matrix d.I d.I K :=
  Matrix.of fun i j => (z i j : K) * (charK x y (d.Zcol (col j))) ^ d.shift i

-- Local arithmetic and Taylor data for the centered minor.
private structure Witness where
  col : d.I → d.Col (Fin (4*d.R.J+1))
  z : d.I → d.I → ℤ
  bound : ∀ i j, |(z i j : ℝ)| ≤ exp d.Cst
  nz : (d.integralMatrix col z).det ≠ 0
  U : Matrix d.I d.I ℂ
  det : f (d.integralMatrix col z).det = U.det
  c : d.I → Fin (d.L + 1) → ℂ
  V : d.I → Fin (d.L + 1) → d.I → ℂ
  same : ∀ i j, label i = label j → ∀ a : Fin (d.L + 1), a.val < d.L → V i a = V j a
  expand : ∀ i, U i = ∑ a, c i a • V i a
  terms : ∀ i a j, ‖c i a * V i a j‖ ≤ exp d.Rst / 6^a.val

private def certify (w : d.Witness) : Minor f d.I (Fin d.dim → Fin d.R.T) where
  L := d.L
  group := label
  size := label_size
  D := d.integralMatrix w.col w.z
  ne := w.nz
  X := d.weights
  C := d.Cst
  R := d.Rst
  arch := by
    intro v hv i j
    rw [integralMatrix, Matrix.of_apply,map_mul,arch_int _ hv]
    exact mul_le_mul (w.bound i j) (d.local_growth v i (w.col j)) (v.nonneg _) (exp_pos _).le
  finite := by
    intro v hv i j
    rw [integralMatrix, Matrix.of_apply,map_mul]
    have h : v (w.z i j : K) ≤ 1 := (isNonarchimedean v hv).apply_intCast_le_one
      (map_zero_le v 1) (map_one v) (fun a => by simp)
    exact (mul_le_of_le_one_left (v.nonneg _) h).trans (d.local_growth v i (w.col j))
  U := w.U
  eq := w.det
  c := w.c
  V := w.V
  same := w.same
  expand := w.expand
  terms := w.terms
  budget := d.costs_ok

private lemma oneD : 1 ≤ dimR K := by
  unfold dimR; exact_mod_cast (show 1 ≤ finrank ℚ K from finrank_pos)

include d in
private lemma largeH : 26 ≤ htB B := by
  unfold htB
  have hd := oneD (K := K)
  linarith only [large_log hd d.h.big,log_nonneg hd]

private lemma largeS : 2340 ≤ (d.len:ℝ) := by
  have hD := oneD (K := K)
  have hh := d.largeH
  have h := mul_le_mul hD hh (by norm_num) (by positivity)
  change _ ≤ ((2*d.R.l+1:ℕ):ℝ)
  linarith only [h,d.R.slo]

private def disk : ℝ := 3.25 * d.len

private def ell (x y : K) (f : K →+* ℂ) : Fin 3 → ℂ :=
  ![Complex.log (f x),Complex.log (f y), 2*π*Complex.I]

private def phase (x y : K) (f : K →+* ℂ) (v : Z) := ∑ i, (v i : ℂ) * ell x y f i

private def delta (v : Z) := -((v d.p : ℂ) / vecB a b d.c d.p) * phase x y f (vecB a b d.c)

private def corrected (v : Z) := phase x y f v + d.delta v

include d in
private lemma phase_exp (v : Z) (t : ℤ) :
    Complex.exp (phase x y f v * t) = f (charK x y v ^ t) := by
  have hx := (map_ne_zero_iff f f.injective).mpr d.h.x0
  have hy := (map_ne_zero_iff f f.injective).mpr d.h.y0
  rw [mul_comm,Complex.exp_int_mul,map_zpow₀]
  simp [phase,ell,Fin.sum_univ_succ,Complex.exp_add,Complex.exp_int_mul,Complex.exp_log hx,
    Complex.exp_log hy,Complex.exp_two_pi_mul_I,charK,map_zpow₀]

include d in
private lemma ell_cost (i : Fin 3) : ‖ell x y f i‖ ≤ costs A A' i := by
  fin_cases i
  · exact (max_le_iff.mp (max_le_iff.mp d.h.ax).1).2
  · exact (max_le_iff.mp (max_le_iff.mp d.h.ay).1).2
  · simp [ell,costs,abs_of_pos Real.pi_pos]; linarith [Real.pi_lt_d4]

private lemma zbound {β : Type} (j : d.Col β) (i : Fin 3) :
    ‖(d.Zcol j i : ℂ)‖ * costs A A' i ≤ 0.02 * d.R.T := by
  have ha := mincost d.h i
  have hu : ‖(d.Zcol j i : ℂ)‖ ≤ 2 * (corner d.R.T (costs A A') i:ℝ) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (d.Zcol_bound j i)
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ costs A A' i by positivity),d.side i]

private lemma phase_bound {β : Type} (j : d.Col β) : ‖phase x y f (d.Zcol j)‖ ≤ 0.06*d.R.T := by
  apply le_trans (norm_sum_le _ _)
  have ht (i : Fin 3) : ‖(d.Zcol j i : ℂ)*ell x y f i‖ ≤ 0.02 * d.R.T := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (d.ell_cost i) (norm_nonneg _)).trans (d.zbound j i)
  refine (sum_le_sum (fun i _ => ht i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; norm_num; linarith

private lemma delta_bound {β : Type} (j : d.Col β) : 2 * ‖d.delta (d.Zcol j)‖ ≤ 1 / 6^d.L := by
  have h1 : 1 ≤ ‖(vecB a b d.c d.p : ℂ)‖ := by
    have h := d.hp
    have hu : (1:ℤ) ≤ |vecB a b d.c d.p| := by rw [le_abs];omega
    simpa using (show (1 : ℝ) ≤ |(vecB a b d.c d.p : ℝ)| by exact_mod_cast hu)
  have h2 : ‖(d.Zcol j d.p : ℂ)‖ ≤ d.R.T := by
    linarith only [d.zbound j d.p, mul_le_mul_of_nonneg_left (mincost d.h d.p)
      (norm_nonneg (d.Zcol j d.p : ℂ)),Nat.cast_nonneg (α := ℝ) d.R.T]
  have h3 : ‖phase x y f (vecB a b d.c)‖ ≤ 2 * exp (-E) := by
    simpa [phase,vecB,ell,Fin.sum_univ_succ,add_assoc] using d.branch
  have hu : log 6 ≤ 1.8 := by
    have he : (6:ℝ)^5 ≤ exp 9 := by
      rw [show (9:ℝ) = (9:ℕ)*1 by norm_num,exp_nat_mul]
      exact le_trans (by norm_num : (6:ℝ)^5 ≤ 2.71^9)
        (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
    have hh := log_le_log (by norm_num : (0:ℝ) < 6^5) he
    rw [log_pow,log_exp] at hh;push_cast at hh;linarith
  have hb : 4 * (d.R.T:ℝ) ≤ exp (E - d.L * log 6) := by
    have hE : 2 * (d.len:ℝ) * d.R.T < E := d.R.err
    have ht := mul_le_mul_of_nonneg_right d.largeS (Nat.cast_nonneg (α := ℝ) d.R.T)
    have hh := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) d.L)
    have hh' : (d.L:ℝ) = (d.len:ℝ)*d.R.T := Nat.cast_mul _ _
    apply le_trans _ (Real.add_one_le_exp _)
    rw [hh'] at hh ⊢; linarith only [hE,ht,hh,Nat.cast_nonneg (α := ℝ) d.R.T]
  rw [exp_sub,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 6)] at hb
  rw [delta,norm_mul,norm_neg,norm_div]
  have ht := (div_le_self (norm_nonneg _) h1).trans h2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul ht h3 (norm_nonneg _) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [exp_neg]
  field_simp at hb ⊢
  linarith

private lemma disk_inside (i : d.I) : 6 * (‖(d.shift i : ℂ)‖ + 1) ≤ d.disk := by
  have h : ‖(d.shift i : ℂ)‖ ≤ (d.R.l : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (d.shift_bound i)
  have hl := d.largeS
  unfold disk len at *
  push_cast at *; linarith

private abbrev Choices := Fin (4*d.R.J+1)
private abbrev Group := Fin d.dim → Fin d.R.T

private def pcost : ℝ := 0.15*d.len*d.R.T / dimR K

private def intcost : ℝ := 4.2*d.R.T*htB B

private def power (i : d.I) := stat i (some none)

private def function (j : d.Col d.Choices) (p : Polynomial ℂ) (z : ℂ) :=
  p.eval z * Complex.exp (phase x y f (d.Zcol j) * z)

private def analytic (col : d.I → d.Col d.Choices) (p : d.I → Polynomial ℂ) (q : d.Group → d.I → ℂ)
    (r : d.I → ℂ) : Matrix d.I d.I ℂ := Matrix.of fun i j =>
  r i * q (label i) j * Taylor.coeff
    (Taylor.twisted (d.function (col j) (p j)) (d.shift i) (d.delta (d.Zcol (col j))))
    (d.shift i) (d.power i)

private structure Algebraic where
  col : d.I → d.Col d.Choices
  p : d.I → Polynomial ℂ
  q : d.Group → d.I → ℂ
  r : d.I → ℂ
  z : d.I → d.I → ℤ
  int_eq : ∀ i j,
    (z i j : ℂ) = r i * q (label i) j * ((p j).taylor (d.shift i : ℂ)).coeff (d.power i)
  hq : ∀ i j, ‖r i * q (label i) j‖ ≤ exp d.intcost
  hp : ∀ j t, ‖t‖ ≤ d.disk → ‖(p j).eval t‖ ≤ exp d.pcost
  nz : (d.integralMatrix col z).det ≠ 0
  det : f (d.integralMatrix col z).det = (d.analytic col p q r).det

private lemma fun_diff (j : d.Col d.Choices) (p : Polynomial ℂ) :
    Differentiable ℂ (d.function j p) :=
  (show Differentiable ℂ (fun z => p.eval z) from fun z => (p.hasDerivAt z).differentiableAt).mul
    (show Differentiable ℂ (fun z => Complex.exp (phase x y f (d.Zcol j) * z)) by fun_prop)

private lemma fun_bound (w : d.Algebraic) (j : d.I) (z : ℂ) (hz : ‖z‖ ≤ d.disk) :
    ‖d.function (w.col j) (w.p j) z‖ ≤ exp (d.pcost + 0.195*d.len*d.R.T) := by
  rw [function,norm_mul,exp_add]
  refine mul_le_mul (w.hp j z hz) ((Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr ?_))
    (norm_nonneg _) (exp_pos _).le
  rw [norm_mul]
  refine (mul_le_mul (d.phase_bound (w.col j)) hz (norm_nonneg _) (by positivity)).trans ?_
  unfold disk; exact le_of_eq (by ring)

private lemma disk_pos : 0 < d.disk := by have := d.largeS; unfold disk; positivity

private lemma int_bound (w : d.Algebraic) (i j : d.I) : |(w.z i j:ℝ)| ≤ exp d.Cst := by
  have h : ‖(w.z i j:ℂ)‖ ≤ exp d.Cst := by
    have hh : ∀ z ∈ Metric.sphere (d.shift i:ℂ) 1, ‖(w.p j).eval z‖ ≤ exp d.pcost := by
      intro z hz
      apply w.hp
      linarith [Taylor.in_disk (d.disk_inside i) hz,norm_nonneg z]
    have hd : Differentiable ℂ (fun z => (w.p j).eval z) :=
      fun z => ((w.p j).hasDerivAt z).differentiableAt
    have hc := Taylor.cauchy hd zero_lt_one (d.power i) hh
    rw [Taylor.coeff_poly,one_pow,div_one] at hc
    rw [w.int_eq, norm_mul, show d.Cst = d.intcost + d.pcost from rfl, exp_add]
    exact mul_le_mul (w.hq i j) hc (norm_nonneg _) (exp_pos _).le
  simpa using h

-- The analytic estimates need only a bound on a disk for each column polynomial.
-- The common vectors are the Taylor coefficients of the untwisted functions at zero.
private def compressible (w : d.Algebraic) : d.Witness where
  col := w.col
  z := w.z
  bound := d.int_bound w
  nz := w.nz
  U := d.analytic w.col w.p w.q w.r
  det := w.det
  c i n := w.r i * Taylor.weight (d.shift i) (d.power i) d.L n
  V i n j := w.q (label i) j * Taylor.piece (d.function (w.col j) (w.p j)) (d.shift i)
    (d.delta (d.Zcol (w.col j))) (d.power i) d.L n
  same := by
    intro i j hij n hn
    funext k; simp only [Taylor.piece, ite_eq_left hn, hij]
  expand := by
    intro i; funext j
    rw [analytic,Matrix.of_apply, Taylor.sum_piece _ _ _ _ d.L, Finset.sum_apply,mul_sum]
    apply Finset.sum_congr rfl
    intro n hn; simp only [Pi.smul_apply,smul_eq_mul]; ring
  terms := by
    intro i n j
    let F := d.function (w.col j) (w.p j)
    let δ := d.delta (d.Zcol (w.col j))
    let t := (d.shift i : ℂ)
    let a := d.power i
    change ‖w.r i * Taylor.weight t a d.L n * (w.q (label i) j * Taylor.piece F t δ a d.L n)‖ ≤ _
    rw [mul_mul_mul_comm, norm_mul]
    have hu := Taylor.piece_est (d.fun_diff (w.col j) (w.p j)) d.disk_pos (exp_pos _).le
      (d.fun_bound w j) (d.disk_inside i) (d.delta_bound (w.col j)) a n
    refine (mul_le_mul (w.hq i j) hu (norm_nonneg _) (exp_pos _).le).trans (le_of_eq ?_)
    simp only [Rst,show d.Cst = d.intcost+d.pcost from rfl,exp_add,exp_log (by norm_num : (0:ℝ)<3)]
    ring

-- Arithmetic factors for the centered columns.
private def blockSize (_d : Data f x y a b B A A' E) := ⌈htB B⌉₊
private def mult := Nat.lcmUpto d.blockSize

private def poly (j : d.Col d.Choices) := Newton.column d.blockSize j.2

private def rawPoly (j : d.Choices) := (Newton.column d.blockSize j.val).taylor (-(d.R.l:ℂ))

private lemma raw_span (j : ℕ) (hj : j ≤ 4 * d.R.J) :
    Polynomial.X^j ∈ Submodule.span ℂ (Set.range d.rawPoly) :=
  Newton.span (h := d.blockSize) (-(d.R.l:ℂ)) j (Nat.lt_succ_of_le hj)

private lemma block_bounds : htB B ≤ d.blockSize ∧ (d.blockSize:ℝ) ≤ htB B + 1 :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (le_trans (by norm_num) d.largeH)).le⟩

private lemma block_pos : 0 < d.blockSize :=
  Nat.cast_pos.mp (by linarith [d.block_bounds.1,d.largeH] : (0:ℝ)<d.blockSize)

private lemma T_scale : 100000000 * scale K ≤ d.R.T := by
  have hd := oneD (K := K)
  have hl : 1 ≤ scale K := le_add_of_nonneg_right (log_nonneg hd)
  have hp : 0.0256 ≤ A * A' := by nlinarith [(max_le_iff.mp d.h.ax).2,(max_le_iff.mp d.h.ay).2]
  have hp' : 0.0256 ≤ dimR K * (A*A') := hp.trans (le_mul_of_one_le_left (by positivity) hd)
  linarith only [d.R.tlo,mul_le_mul_of_nonneg_left hp' (show 0 ≤ scale K by positivity),hl]

private lemma poly_bound (j : d.Col d.Choices) (z : ℂ) (hz : ‖z‖ ≤ d.disk) :
    ‖(d.poly j).eval z‖ ≤ exp d.pcost := by
  have hd := oneD (K := K)
  have hl : 1 ≤ scale K := le_add_of_nonneg_right (log_nonneg hd)
  have hL : 0 ≤ scale K := by linarith
  have h : (j.2.val:ℝ) ≤ 4*d.R.J := by
    exact_mod_cast Nat.le_of_lt_succ j.2.isLt
  have hu : j.2.val * scale K ≤ 2*(d.R.T:ℝ)*htB B := by
    linarith only [mul_le_mul_of_nonneg_right h hL,d.R.jhi]
  apply Newton.column_cost hd (show scale K = 1 + log (dimR K) from rfl) d.largeH
    d.block_bounds.1 d.block_bounds.2 d.R.slo d.T_scale hu
  have hs : (d.len:ℝ) ≤ 90.12 * dimR K * htB B := d.R.shi
  unfold disk at hz
  linarith only [hz,hs,mul_le_mul_of_nonneg_left d.block_bounds.1 (show 0 ≤ dimR K by positivity),
    le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) d.blockSize) hd,
    Nat.cast_nonneg (α := ℝ) d.blockSize]

private lemma coeff_int (j : d.Col d.Choices) (i : d.I) :
    ∃ n : ℤ,
      (n:ℂ) = (d.mult:ℂ)^(d.power i) * ((d.poly j).taylor (d.shift i : ℂ)).coeff (d.power i) :=
  Newton.col_integral _ _ d.block_pos _ _

private def mval (v : Z) (t : Fin d.dim) : ℤ := μ (vecB a b d.c) d.p v (d.F.j t)

private def mfun (v : Z) (t : Fin d.dim) : ℂ := d.mval v t

private def fac (u : d.Group) (v : Z) := binProd (fun t => (u t).val) (d.mfun v)

private def clear (i : d.I) : ℂ := (d.mult : ℂ)^(d.power i)

private lemma fac_int (u : d.Group) (v : Z) : ∃ n : ℤ, (n:ℂ) = d.fac u v := by
  choose n hn using fun t => Newton.int_value (d.mval v t) (u t).val
  exact ⟨∏ t, n t,by rw [Int.cast_prod]; exact prod_congr rfl (fun i _ => hn i)⟩

private lemma int_data (col : d.I → d.Col d.Choices) : ∃ z : d.I → d.I → ℤ,
    ∀ i j, (z i j : ℂ) = d.clear i * d.fac (label i) (d.Zcol (col j)) *
      ((d.poly (col j)).taylor (d.shift i:ℂ)).coeff (d.power i) := by
  choose n hn using (fun i j => d.coeff_int (col j) i)
  choose m hm using (fun i j => d.fac_int (label i) (d.Zcol (col j)))
  refine ⟨fun i j => m i j * n i j, ?_⟩
  intro i j; rw [Int.cast_mul,hn,hm,clear];ring

include d in
private lemma B_pos : 1 ≤ B := by
  have hb : 70000000000 * dimR K ^ 2 < B := d.h.big
  nlinarith [oneD (K := K)]

private lemma mval_bound (j : d.Col d.Choices) (i : Fin d.dim) (n : Fin d.R.T) :
    ‖d.mfun (d.Zcol j) i‖ + n.val ≤ 2 * B * d.R.T := by
  have hb1 := d.B_pos
  have hv (l : Fin 3) : |(vecB a b d.c l : ℝ)| ≤ B+1 := by
    fin_cases l <;> simp only [vecB,Matrix.cons_val_zero,Fin.reduceFinMk] <;>
      first | exact d.hc | exact d.h.aB.trans (by linarith) | exact d.h.bB.trans (by linarith)
  have hz (l : Fin 3) : |(d.Zcol j l : ℝ)| ≤ 0.125 * d.R.T := by
    have hh := d.zbound j l
    rw [Complex.norm_intCast] at hh
    linarith only [hh, mul_le_mul_of_nonneg_left (mincost d.h l) (abs_nonneg (d.Zcol j l : ℝ))]
  have hm (l r : Fin 3) : |(vecB a b d.c l : ℝ) * d.Zcol j r| ≤ (B+1)*(0.125*d.R.T) := by
    rw [abs_mul]; exact mul_le_mul (hv l) (hz r) (abs_nonneg _) (by positivity)
  rw [mfun, Complex.norm_intCast,mval,μ,Int.cast_sub,Int.cast_mul,Int.cast_mul]
  refine (add_le_add_left (abs_sub _ _) _).trans ?_
  have hn : (n.val:ℝ) ≤ d.R.T := by exact_mod_cast n.isLt.le
  linarith only [hm d.p (d.p.succAbove (d.F.j i)),hm (d.p.succAbove (d.F.j i)) d.p, hn,
    le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) d.R.T) hb1, Nat.cast_nonneg (α := ℝ) d.R.T]

private lemma clear_fac_bound (i : d.I) (j : d.Col d.Choices) :
    ‖d.clear i * d.fac (label i) (d.Zcol j)‖ ≤ exp d.intcost := by
  have hB := d.B_pos
  have hH := d.largeH
  have hd := d.degree_le
  have hc := Newton.lcm_bound hH d.block_bounds.1 d.block_bounds.2
  have hm : 0 < (d.mult:ℝ) := Nat.cast_pos.mpr (Nat.lcmUpto_pos _)
  have hclear : ‖d.clear i‖ ≤ exp (d.R.T * (3.1 * htB B)) := by
    rw [clear,norm_pow,Complex.norm_natCast,← exp_log hm,← exp_nat_mul,exp_le_exp]
    exact mul_le_mul (Nat.cast_le.mpr ((i.2.val (some none)).isLt.le)) hc
      (log_nonneg (by exact_mod_cast (show 1 ≤ d.mult from Nat.lcmUpto_pos _))) (by positivity)
  have ha : (∑ t, ((label i t).val:ℝ)) ≤ d.R.T := by
    exact_mod_cast (show ∑ t, (label i t).val ≤ d.R.T by have := free_sum i;omega)
  have hfac : ‖d.fac (label i) (d.Zcol j)‖ ≤ exp (d.R.T * htB B + 2 * d.R.T) := by
    rw [fac,binProd,norm_prod]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun t _ => Newton.eval_bound
      (by positivity : 0 ≤ 2*B) (Nat.cast_nonneg d.R.T) (d.mval_bound j t (label i t)))).trans ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,
      ← exp_log (by positivity : 0 < 2*B),← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
    rw [← Nat.cast_sum] at ha
    have hhl : log (2*B) ≤ htB B := by unfold htB;linarith
    exact add_le_add (mul_le_mul ha hhl (log_nonneg (by linarith)) (by positivity))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity))
  rw [norm_mul]
  refine (mul_le_mul hclear hfac (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,intcost]
  linarith only [mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (α := ℝ) d.R.T),
    Nat.cast_nonneg (α := ℝ) d.R.T]

-- The monomial matrix and the integer matrix use different centers.
private def offset : Z := fun i => 2 * corner d.R.T (costs A A') i

private def total (j : d.Col d.Choices) : Z := ∑ t, (j.1 t).val

private def rawU (j : d.Col d.Choices) := ∑ t, d.U (j.1 t)

private def rawX (j : d.Col d.Choices) := ∏ t, f (charK x y (j.1 t))

private lemma total_eq (j : d.Col d.Choices) : d.total j = d.Zcol j + d.offset := by
  funext i; simp [total,Zcol,offset,Finset.sum_apply]

private lemma proj_lin (v w : Z) :
    proj0 a b d.c d.p (v+w) = proj0 a b d.c d.p v + proj0 a b d.c d.p w := by
  unfold proj0
  rw [show liftZ (v+w) = liftZ v + liftZ w by ext; simp [liftZ],map_add]

private lemma total_proj (j : d.Col d.Choices) :
    proj0 a b d.c d.p (d.total j) = ∑ i, proj0 a b d.c d.p (j.1 i) := by
  unfold total proj0
  rw [show liftZ (∑ i, (j.1 i).val) = ∑ i, liftZ (j.1 i) by
    funext r; simp [liftZ,Finset.sum_apply],map_sum]

private lemma mfun_eq (v : Z) (i : Fin d.dim) : d.mfun v i = proj0 a b d.c d.p v (d.F.j i) :=
  (minor_eq _ _ _ _).symm

private lemma rawU_eq (j : d.Col d.Choices) (i : Fin d.dim) :
    d.rawU j i = d.mfun (d.Zcol j) i + d.mfun d.offset i := by
  rw [d.mfun_eq,d.mfun_eq,← Pi.add_apply,← d.proj_lin,← d.total_eq,d.total_proj,Finset.sum_apply,
    rawU,Finset.sum_apply]; rfl

private lemma rawX_eq (j : d.Col d.Choices) :
    d.rawX j = f (charK x y (d.Zcol j)) * f (charK x y d.offset) := by
  have h (v w : Z) : charK x y (v+w) = charK x y v * charK x y w := by
    simp only [charK,Pi.add_apply,zpow_add₀ d.h.x0,zpow_add₀ d.h.y0]; ring
  rw [← map_mul,← h,← d.total_eq]
  simp [rawX,total,Fin.prod_univ_succ,Fin.sum_univ_succ,h]

private lemma rawX_ne (j : d.Col d.Choices) : d.rawX j ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro t _
  exact (map_ne_zero_iff f f.injective).mpr
    (mul_ne_zero (zpow_ne_zero _ d.h.x0) (zpow_ne_zero _ d.h.y0))

private lemma rawX_pow (j : d.Col d.Choices) (i : d.I) :
    d.rawX j ^ i.1.val * d.rawX j ^ (-(d.R.l:ℤ)) =
      f (charK x y (d.Zcol j)) ^ d.shift i * f (charK x y d.offset) ^ d.shift i := by
  rw [← zpow_natCast,← zpow_add₀ (d.rawX_ne j),d.rawX_eq,mul_zpow,← sub_eq_add_neg];rfl

private def phaseMap : V 2 →ₗ[ℂ] ℂ :=
  ∑ i : Fin 2, (ell x y f (d.p.succAbove i) / vecB a b d.c d.p) • LinearMap.proj i

private lemma phaseMap_eq (v : Z) : d.phaseMap (proj0 a b d.c d.p v) = d.corrected v := by
  have h0 : (vecB a b d.c d.p : ℂ) ≠ 0 := by exact_mod_cast d.hp
  unfold corrected delta phase
  rw [Fin.sum_univ_succAbove _ d.p,
    Fin.sum_univ_succAbove (fun i => (vecB a b d.c i:ℂ) * ell x y f i) d.p]
  simp only [phaseMap,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply,
    proj0,minorMap,LinearMap.coe_mk,AddHom.coe_mk,liftZ]
  simp only [Fin.sum_univ_succ]
  field_simp
  ring

private lemma difference (j k : d.Col d.Choices) :
    proj0 a b d.c d.p (d.Zcol j) - proj0 a b d.c d.p (d.Zcol k) ∈ d.F.W := by
  have hh : proj0 a b d.c d.p (d.total j) - proj0 a b d.c d.p (d.total k) ∈ d.F.W := by
    rw [d.total_proj,d.total_proj,← sum_sub_distrib]
    exact Submodule.sum_mem _ fun i _ => d.F.alongW _ (j.1 i).property _ (k.1 i).property
  rwa [d.total_eq,d.total_eq,d.proj_lin,d.proj_lin,add_sub_add_right_eq_sub] at hh

private lemma correction_affine (col : d.I → d.Col d.Choices) :
    ∃ (L : Grid.V d.dim →ₗ[ℂ] ℂ) (c : ℂ), ∀ j,
      d.corrected (d.Zcol (col j)) = L (d.mfun (d.Zcol (col j))) + c := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp d.card_pos
  let L := d.phaseMap.comp (d.F.W.subtype.comp d.F.E.symm.toLinearMap)
  let z := fun j => d.Zcol (col j)
  refine ⟨L, d.corrected (z i) - L (d.mfun (z i)),fun j => ?_⟩
  let u : d.F.W := ⟨_,d.difference (col j) (col i)⟩
  have he : d.F.E u = d.mfun (z j) - d.mfun (z i) := by
    funext k; rw [d.F.coords,Pi.sub_apply,d.mfun_eq,d.mfun_eq];rfl
  have hm : L (d.mfun (z j) - d.mfun (z i)) = d.corrected (z j) - d.corrected (z i) := by
    rw [← he]
    change d.phaseMap (d.F.E.symm (d.F.E u)).val = _
    rw [LinearEquiv.symm_apply_apply]
    change d.phaseMap (proj0 a b d.c d.p (z j) - proj0 a b d.c d.p (z i)) = _
    rw [map_sub,d.phaseMap_eq,d.phaseMap_eq]
  rw [map_sub] at hm
  change d.corrected (z j) = L (d.mfun (z j)) + _
  linear_combination -hm

-- A row of the centered minor stripped of its Newton factors.
private def body (col : d.I → d.Col d.Choices) (t : Fin d.len) (n : ℕ) (j : d.I) :=
  ((d.poly (col j)).taylor ((t.val:ℂ) - d.R.l)).coeff n *
    (f (charK x y (d.Zcol (col j)))) ^ ((t.val:ℤ) - d.R.l)

private def base (col : d.I → d.Col d.Choices) : Matrix d.I d.I ℂ := Matrix.of fun i j =>
  d.clear i * d.fac (label i) (d.Zcol (col j)) * d.body col i.1 (d.power i) j

private lemma base_map (col : d.I → d.Col d.Choices) (z : d.I → d.I → ℤ)
    (hz : ∀ i j, (z i j : ℂ) = d.clear i * d.fac (label i) (d.Zcol (col j)) *
      ((d.poly (col j)).taylor (d.shift i : ℂ)).coeff (d.power i)) :
    f (d.integralMatrix col z).det = (d.base col).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [integralMatrix,base,body,map_zpow₀,hz,shift,mul_assoc]

private lemma make_index (t : Fin d.len) (n : ℕ) (u : Fin d.dim → ℕ) (hu : n + ∑ i, u i < d.R.T) :
    ∃ r : d.I, r.1 = t ∧ d.power r = n ∧ ∀ i, (label r i).val = u i := by
  let a : Coords d.dim → Fin d.R.T := fun j => match j with
    | none => ⟨d.R.T-1-(n+∑ i,u i),by omega⟩
    | some none => ⟨n,by omega⟩
    | some (some i) => ⟨u i, by
        have h := single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_univ i); omega⟩
  have ha : ∑ j, (a j).val = d.R.T-1 := by
    rw [Fintype.sum_option,Fintype.sum_option]
    change d.R.T-1-(n+∑ i,u i) + (n+∑ i,u i) = d.R.T-1
    omega
  exact ⟨⟨t,a,ha⟩,rfl,rfl,fun _ => rfl⟩

private lemma available (i : d.I) : d.power i + ∑ j, (label i j).val < d.R.T := by
  have h := free_sum i
  have ht := d.T_pos
  unfold freeCount at h; unfold power; omega

private lemma body_closed (col : d.I → d.Col d.Choices) (t : Fin d.len) (n l : ℕ)
    (hn : n + l < d.R.T)
    (q : d.I → Prop) (hq : ∀ i, d.power i = n → q i) :
    closed (fun j => d.mfun (d.Zcol (col j))) (rowsOf (d.base col) q) l (d.body col t n) := by
  intro u hu
  obtain ⟨i,hi,ha,hb⟩ := d.make_index t n u (by omega)
  have hne : d.clear i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero _))
  have hm := (rowsOf (d.base col) q).smul_mem (d.clear i)⁻¹ (row_mem _ i (hq _ ha))
  convert hm using 1
  funext j
  simp only [Pi.smul_apply,smul_eq_mul,base,Matrix.of_apply,hi,ha,fac,hb]
  rw [mul_assoc (d.clear i),inv_mul_cancel_left₀ hne]

private lemma base_ne (col : d.I → d.Col d.Choices)
    (hne : ((d.rows d.rawPoly).submatrix id col).det ≠ 0) : (d.base col).det ≠ 0 := by
  let P := (d.rows d.rawPoly).submatrix id col
  let y' := fun j => d.rawX (col j) ^ (-(d.R.l:ℤ))
  have hP : (P * Matrix.diagonal y').det ≠ 0 := by
    rw [Matrix.det_mul,Matrix.det_diagonal]
    exact mul_ne_zero hne (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (d.rawX_ne _))
  apply pass_rank _ _ hP
  intro i
  let u := fun t => (label i t).val
  have h := d.body_closed col i.1 (d.power i) (0 + ∑ t, u t)
    (by rw [zero_add]; exact d.available i) (fun _ => True) (fun _ _ => trivial)
  have hm := (h.powers u univ (fun j => d.rawU (col j)) (d.mfun d.offset)
    (fun j => d.rawU_eq (col j))).mem
  let w := (f (charK x y d.offset)) ^ d.shift i * ((d.power i).factorial : ℂ)
  convert (rowsOf (d.base col) (fun _ => True)).smul_mem w hm using 1
  funext j
  rw [Matrix.mul_diagonal,show P i j = (d.rows d.rawPoly) i (col j) from rfl]
  change (d.rawX (col j) ^ i.1.val * (∏ t, d.rawU (col j) t ^ u t) *
    ((d.power i).factorial * ((d.rawPoly (col j).2).taylor (i.1.val:ℂ)).coeff (d.power i))) *
    d.rawX (col j) ^ (-(d.R.l:ℤ)) =
      w * ((∏ t, d.rawU (col j) t ^ u t) * d.body col i.1 (d.power i) j)
  rw [rawPoly,Polynomial.taylor_taylor,← sub_eq_add_neg,body]
  unfold w poly
  have he := d.rawX_pow (col j) i
  unfold shift at he ⊢
  linear_combination (∏ t, d.rawU (col j) t ^ u t) * ((d.power i).factorial : ℂ) *
    (((Newton.column d.blockSize (col j).2.val).taylor ((i.1.val:ℂ)-d.R.l)).coeff (d.power i)) * he

private def contribution (col : d.I → d.Col d.Choices) (i : d.I) (n : ℕ) (j : d.I) : ℂ :=
  d.clear i / (d.power i - n).factorial * (d.fac (label i) (d.Zcol (col j)) *
    ((d.corrected (d.Zcol (col j))) ^ (d.power i - n) * d.body col i.1 n j))

private lemma contribution_lower (col : d.I → d.Col d.Choices) (i : d.I) (n : ℕ)
    (hn : n < d.power i) :
    d.contribution col i n ∈ rowsOf (d.base col) (fun r => d.power r < d.power i) := by
  obtain ⟨L,c,he⟩ := d.correction_affine col
  let u := fun k => (label i k).val
  have h := d.body_closed col i.1 n ((∑ k, u k) + (d.power i - n))
    (by have hi := d.available i; unfold u; omega) (fun r => d.power r < d.power i)
    (fun _ h => h.trans_lt hn)
  have hm := (h.pow (d.power i-n) L c he) u le_rfl
  exact Submodule.smul_mem _ (d.clear i / ((d.power i-n).factorial:ℂ)) hm

private lemma contribution_eq (col : d.I → d.Col d.Choices) (i : d.I) :
    d.contribution col i (d.power i) = d.base col i := by
  funext j; simp [contribution,base,mul_assoc]

private lemma analytic_row (col : d.I → d.Col d.Choices) (i : d.I) :
    d.analytic col (fun j => d.poly (col j))
      (fun u j => d.fac u (d.Zcol (col j))) d.clear i =
    ∑ n ∈ range (d.power i + 1), d.contribution col i n := by
  funext j
  let v := d.Zcol (col j)
  have hδ : d.delta v = d.corrected v - phase x y f v := by rw [corrected,add_sub_cancel_left]
  rw [analytic, Matrix.of_apply]
  unfold function
  rw [show d.delta (d.Zcol (col j)) = _ from hδ,
    Taylor.twisted_poly,d.phase_exp, map_zpow₀, mul_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro n _
  unfold contribution body shift
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  unfold v
  ring

private lemma determinant (col : d.I → d.Col d.Choices) :
    (d.base col).det = (d.analytic col (fun j => d.poly (col j))
      (fun u j => d.fac u (d.Zcol (col j))) d.clear).det := by
  symm
  apply shear _ _ d.power
  intro i
  rw [d.analytic_row,Finset.sum_range_succ,d.contribution_eq,add_sub_cancel_right]
  exact Submodule.sum_mem _ fun n hn => d.contribution_lower col i n (mem_range.mp hn)

end Data
end Construction

private theorem realize {f : K →+* ℂ} {x y : K} {a b : ℤ} {B A A' E : ℝ}
    (d : Construction.Data f x y a b B A A' E) : Nonempty d.Algebraic := by
  classical
  obtain ⟨col,hcol⟩ := d.square d.rawPoly d.raw_span
  obtain ⟨z,hz⟩ := d.int_data col
  have he := d.base_map col z hz
  have hn : (d.integralMatrix col z).det ≠ 0 := by
    intro h
    apply d.base_ne col hcol
    rw [← he,h,map_zero]
  exact ⟨⟨col,(fun j => d.poly (col j)),(fun u j => d.fac u (d.Zcol (col j))),
    d.clear,z,hz,(fun i j => d.clear_fac_bound i (col j)),(fun j => d.poly_bound (col j)),
    hn, he.trans (d.determinant col)⟩⟩

/-- The case `Hard` does not occur. -/
public theorem extract {f : K →+* ℂ} {x y : K} {a b : ℤ} {B A A' E : ℝ}
    (h : Hard f x y a b B A A' E) : False := by
  obtain ⟨d⟩ := Construction.init h
  obtain ⟨w⟩ := realize d
  exact (d.certify (d.compressible w)).impossible

end MatveevTwoLogsComplex.Internal

end

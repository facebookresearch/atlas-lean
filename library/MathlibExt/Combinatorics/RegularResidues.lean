/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RegularConditioning
import MathlibExt.NumberTheory.LinearCongruenceCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Residue counts by switching two pairs

Starting with colors `(a,a)` and `(0,0)`, exchange one stub in each pair. This subtracts
`2a` from the partner sum at `a` and changes no other nonzero color's sum. The switch can
be iterated at most `p²` times to reach any prescribed vector of nonzero-color sums. We
allow the window to widen by four at each step to cover the changed stubs.
-/

noncomputable section
namespace MathlibExt.Combinatorics.RegularPairing
open MathlibExt.GraphTheory.UndirectedConfigurationModelWanted Finset Equiv Filter Real

variable {n d p : ℕ} [NeZero p]
private abbrev Stub (n d : ℕ) := HalfEdge (fun _ : Fin n ↦ d)
private abbrev Pair (n d : ℕ) := Matching (fun _ : Fin n ↦ d)
private abbrev NZ (p : ℕ) := {a : ZMod p // a ≠ 0}
private abbrev Vec (p : ℕ) := NZ p → ZMod p
variable (x : Fin n → ZMod p)

private def cell (σ : Pair n d) (a b : ZMod p) :=
  univ.filter fun i : Stub n d ↦ x i.1 = a ∧ x (σ.val i).1 = b

private def step (a : NZ p) (r : Vec p) : Vec p :=
  fun b ↦ if b = a then r b - 2 * a.val else r b

private def mean (d : ℕ) (a : ZMod p) : ℝ :=
  (#(univ.filter fun i ↦ x i = a) : ℝ) * d / p

open Classical in
private def window (d : ℕ) (w : ℝ) (k : ℕ) (r : Vec p) :=
  univ.filter fun σ : Pair n d ↦
    (∀ a b, |(#(cell x σ a b) : ℝ) - mean x d a| ≤ w + 4 * k) ∧
      ∀ a : NZ p, residue x σ a = r a

omit [NeZero p] in
private lemma swap_sum {A : Type} [AddCommGroup A] (g : ZMod p → ZMod p → A)
    (σ : Pair n d) (a : NZ p) (u v : Stub n d) (hu : u ∈ cell x σ a a)
    (hv : v ∈ cell x σ 0 0) :
    let τ := relabel (swap u v) σ
    ∑ i, g (x i.1) (x (τ.val i).1) = (∑ i, g (x i.1) (x (σ.val i).1)) +
      ((g a 0 - g a a) + (g 0 a - g 0 0)) + ((g a 0 - g a a) + (g 0 a - g 0 0)) := by
  intro τ
  obtain ⟨cu, cu'⟩ := (mem_filter.mp hu).2
  obtain ⟨cv, cv'⟩ := (mem_filter.mp hv).2
  have uv : u ≠ v := by intro e; exact a.prop (cu.symm.trans (e ▸ cv))
  have ua := (σ.prop u).1
  have vb := (σ.prop v).1
  have ub : σ.val u ≠ v := fun e ↦ a.prop (cu'.symm.trans (by rw [e,cv]))
  have va : σ.val v ≠ u := fun e ↦ ub (by rw [← e, (σ.prop v).2])
  have tu : τ.val u = σ.val v := by
    change swap u v (σ.val ((swap u v).symm u)) = _
    simp [swap_apply_of_ne_of_ne va vb]
  have tv : τ.val v = σ.val u := by
    change swap u v (σ.val ((swap u v).symm v)) = _
    simp [swap_apply_of_ne_of_ne ua ub]
  have tu' : τ.val (σ.val u) = v := by simpa only [tv] using (τ.prop v).2
  have tv' : τ.val (σ.val v) = u := by simpa only [tu] using (τ.prop u).2
  let c := g a 0 - g a a
  let b := g 0 a - g 0 0
  have diff (i : Stub n d) : g (x i.1) (x (τ.val i).1) - g (x i.1) (x (σ.val i).1) =
      ((if i = u then c else 0) + (if i = v then b else 0)) +
        ((if i = σ.val u then c else 0) + (if i = σ.val v then b else 0)) := by
    by_cases h : i = u ∨ i = v ∨ i = σ.val u ∨ i = σ.val v
    · rcases h with rfl|rfl|rfl|rfl <;>
        simp [tu, tv, tu', tv', cu, cu', cv, cv', ua, ub, va, vb, uv, ua.symm, ub.symm,
          va.symm, vb.symm, uv.symm, (σ.prop _).2, c, b]
    push Not at h
    obtain ⟨i₁,i₂,i₃,i₄⟩ := h
    have e : τ.val i = σ.val i := by
      change swap u v (σ.val (swap u v i)) = _
      rw [swap_apply_of_ne_of_ne i₁ i₂]
      exact swap_apply_of_ne_of_ne (fun r ↦ i₃ (by rw [← r, (σ.prop i).2]))
        (fun r ↦ i₄ (by rw [← r, (σ.prop i).2]))
    simp [e,i₁,i₂,i₃,i₄]
  have h := sum_congr (s₁ := univ) rfl (fun i _ ↦ diff i)
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h
  exact (sub_eq_iff_eq_add'.mp h).trans (add_assoc ..).symm

private lemma swapped {σ : Pair n d} {r : Vec p} {k : ℕ} {w : ℝ} (a : NZ p)
    (hs : σ ∈ window x d w k r) {u v} (hu : u ∈ cell x σ a a) (hv : v ∈ cell x σ 0 0) :
    let τ := relabel (swap u v) σ
    τ ∈ window x d w (k + 1) (step a r) ∧ u ∈ cell x τ a 0 ∧ v ∈ cell x τ 0 a := by
  intro τ
  obtain ⟨win, res⟩ := (mem_filter.mp hs).2
  obtain ⟨cu,cu'⟩ := (mem_filter.mp hu).2
  obtain ⟨cv,cv'⟩ := (mem_filter.mp hv).2
  have qa : σ.val v ≠ u := fun e ↦ a.prop (cu.symm.trans (by rw [← e]; exact cv'))
  have qb : σ.val u ≠ v := fun e ↦ a.prop (cu'.symm.trans (by rw [e]; exact cv))
  refine ⟨mem_filter.mpr ⟨mem_univ _, fun b c ↦ ?_, fun b ↦ ?_⟩, mem_filter.mpr
    ⟨mem_univ _, cu, ?_⟩, mem_filter.mpr ⟨mem_univ _, cv, ?_⟩⟩
  · let f := fun i j : ZMod p ↦ if i = b ∧ j = c then (1:ℝ) else 0
    have eq (γ : Pair n d) : (#(cell x γ b c) : ℝ) = ∑ i, f (x i.1) (x (γ.val i).1) := by
      simp [f, cell, card_filter, -sum_boole]
    have e := swap_sum x f σ a u v hu hv
    dsimp only at e
    rw [← eq τ, ← eq σ] at e
    have bounds (i j) : 0 ≤ f i j ∧ f i j ≤ 1 := by unfold f; split <;> simp
    have hw := abs_le.mp (win b c)
    rw [e, Nat.cast_add, Nat.cast_one]
    apply abs_le.mpr
    constructor <;> linarith [bounds a 0, bounds 0 a, bounds a a, bounds 0 0]
  · have eq := swap_sum x (fun i j ↦ if i = b.val then j else 0) σ a u v hu hv
    change residue x τ b = residue x σ b + _ + _ at eq
    rw [eq, res, step]
    by_cases h : b = a
    · subst b; simp [Ne.symm a.prop]; ring
    · simp [Ne.symm b.prop, show a.val ≠ b.val from fun e ↦ h (Subtype.ext e.symm), h]
  · change x (swap u v (σ.val (swap u v u))).1 = 0
    rwa [swap_apply_left, swap_apply_of_ne_of_ne qa (σ.prop v).1]
  · change x (swap u v (σ.val (swap u v v))).1 = _
    rwa [swap_apply_right, swap_apply_of_ne_of_ne (σ.prop u).1 qb]

private lemma switch_count (d : ℕ) (w : ℝ) (k : ℕ) (r : Vec p) (a : NZ p) :
    ∑ σ ∈ window x d w k r, #(cell x σ a a) * #(cell x σ 0 0) ≤
      ∑ τ ∈ window x d w (k + 1) (step a r), #(cell x τ a 0) * #(cell x τ 0 a) := by
  let S := (window x d w k r).sigma fun σ ↦ cell x σ a a ×ˢ cell x σ 0 0
  let T := (window x d w (k + 1) (step a r)).sigma fun τ ↦ cell x τ a 0 ×ˢ cell x τ 0 a
  let f := fun z : Σ _ : Pair n d, Stub n d × Stub n d ↦
    (⟨relabel (swap z.2.1 z.2.2) z.1, z.2⟩ : Σ _ : Pair n d, Stub n d × Stub n d)
  have inv : Function.Involutive f := by
    rintro ⟨σ,u,v⟩; simp only [f]; congr 1; ext i : 2; simp [relabel]
  have h : #S ≤ #T := by
    refine card_le_card_of_injOn f ?_ inv.injective.injOn
    rintro ⟨σ,u,v⟩ h
    obtain ⟨hs,hp⟩ := mem_sigma.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    obtain ⟨ht,hu',hv'⟩ := swapped x a hs hu hv
    exact mem_sigma.mpr ⟨ht, mem_product.mpr ⟨hu',hv'⟩⟩
  simpa only [S, T, card_sigma, card_product] using h

-- At step k the absolute error is at most w + 4k. We use the same larger error for
-- every step, including the last, and compare the product of the two cell counts.
private lemma step_le (d k : ℕ) (a : NZ p) (r : Vec p) {w q : ℝ} (hq : 1 ≤ q)
    (hk : k < p * p) (err : ∀ b, let E := w + 4 * (p : ℝ) ^ 2
      0 < mean x d b - E ∧ mean x d b + E ≤ q * (mean x d b - E)) :
    (#(window x d w k r) : ℝ) ≤ q ^ 2 * #(window x d w (k + 1) (step a r)) := by
  let E := w + 4 * (p : ℝ) ^ 2
  let L := fun b ↦ mean x d b - E
  let S := window x d w k r
  let T := window x d w (k + 1) (step a r)
  have e : w + 4 * ((k + 1 : ℕ) : ℝ) ≤ E := by
    have : ((k + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast (show k + 1 ≤ p ^ 2 by nlinarith)
    unfold E; linarith
  have low (σ) (h : σ ∈ S) (b) : L b ≤ (#(cell x σ b b) : ℝ) := by
    have t := (abs_le.mp ((mem_filter.mp h).2.1 b b)).1
    unfold L; push_cast at e; linarith
  have up (τ) (h : τ ∈ T) (b c) : (#(cell x τ b c) : ℝ) ≤ q * L b := by
    apply le_trans _ (err b).2
    have t := (abs_le.mp ((mem_filter.mp h).2.1 b c)).2
    change _ ≤ mean x d b + E; linarith
  have pos (b) : 0 < L b := (err b).1
  have pc := mul_pos (pos a.val) (pos 0)
  apply (mul_le_mul_iff_left₀ pc).mp
  have h := (Nat.cast_le (α := ℝ)).mpr (switch_count x d w k r a)
  simp only [Nat.cast_sum, Nat.cast_mul] at h
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum (fun σ hσ ↦ mul_le_mul (low σ hσ a.val) (low σ hσ 0)
    (pos 0).le (Nat.cast_nonneg _))).trans (h.trans ?_)
  rw [show q ^ 2 * (#T : ℝ) * (L a * L 0) = (#T : ℝ) * ((q * L a) * (q * L 0)) by ring,
    ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun τ hτ ↦ mul_le_mul (up τ hτ _ _) (up τ hτ _ _) (Nat.cast_nonneg _)
    (mul_nonneg (by linarith) (pos _).le)

private lemma reach [Fact p.Prime] (hp : 2 < p) (d : ℕ) {q w : ℝ} (hq : 1 ≤ q)
    (h : ∀ k < p * p, ∀ a r, (#(window x d w k r) : ℝ) ≤
      q ^ 2 * #(window x d w (k + 1) (step a r))) (v : Vec p) :
    (#(window x d w 0 0) : ℝ) ≤ q^(2*(p * p)) *
      #(univ.filter (fun σ : Pair n d ↦ ∀ a : NZ p, residue x σ a = v a)) := by
  have repeatStep (r : Vec p) (a : NZ p) (k l : ℕ) (hk : k + l ≤ p * p) :
      (#(window x d w k r) : ℝ) ≤ q^(2*l) * #(window x d w (k+l) (fun b ↦
        if b = a then r b - l * (2 * a.val) else r b)) := by
    induction l with
    | zero => simp
    | succ l ih =>
      refine (ih (by omega)).trans ?_
      rw [Nat.mul_succ, pow_add, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (h (k+l) (by omega) a _).trans_eq ?_
      congr 4; funext b; by_cases hba : b = a
      · simp only [step, ite_eq_left hba, Nat.cast_succ]; ring
      · simp [step, hba]
  have aux (U : Finset (NZ p)) : ∃ k ≤ #U * p, (#(window x d w 0 0) : ℝ) ≤ q^(2*k) *
      #(window x d w k (fun b ↦ if b ∈ U then v b else 0)) := by
    induction U using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp; rfl⟩
    | @insert a U ha ih =>
      obtain ⟨k, hk, e⟩ := ih
      have two : (2 : ZMod p) ≠ 0 := by
        simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp))
      let l := (-v a / (2 * a.val)).val
      have eq : (l : ZMod p) * (2 * a.val) = -v a := by
        unfold l; rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ (mul_ne_zero two a.prop)]
      have lt : l < p := ZMod.val_lt _
      have le : k + l ≤ #(insert a U) * p := by rw [card_insert_of_notMem ha, Nat.succ_mul]; omega
      have bound : #(insert a U) ≤ p := (card_le_univ _).trans
        ((Fintype.card_subtype_le _).trans_eq (ZMod.card p))
      refine ⟨k+l,le,e.trans ?_⟩
      rw [mul_add, pow_add, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (repeatStep _ a k l (le.trans (Nat.mul_le_mul_right p bound))).trans_eq ?_
      congr 4; funext b; by_cases h : b = a <;> simp [h, ha, eq]
  obtain ⟨k, hk, e⟩ := aux univ
  have bound : k ≤ p * p := hk.trans (Nat.mul_le_mul_right _
    ((card_le_univ _).trans ((Fintype.card_subtype_le _).trans_eq (ZMod.card p))))
  simp only [mem_univ, ite_true] at e
  refine e.trans (mul_le_mul (pow_le_pow_right₀ hq (Nat.mul_le_mul_left _ bound))
    (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _) (by positivity))
  exact fun σ hs ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.2⟩

open scoped Topology

-- The relative error is bounded uniformly in the coloring by
-- `2 p² (C √(n log n) + 4 p²) / n`, since all classes have size at least `n / (2p)`.
private lemma margins (d p : ℕ) [NeZero p] (hd : 3 ≤ d) {q C : ℝ} (hq : 1 < q) :
    ∀ᶠ n in atTop, ∀ x : Fin n → ZMod p, ∀ a,
      n ≤ 2 * p * #(univ.filter fun i ↦ x i = a) →
      let E := C * √(n * log n) + 4 * (p : ℝ) ^ 2
      0 < mean x d a - E ∧ mean x d a + E ≤ q * (mean x d a - E) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos _)
  have h : Tendsto (fun n : ℕ ↦ (C * √(n * log n) + 4 * (p : ℝ) ^ 2) / n) atTop (𝓝 0) := by
    have h₁ := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).sqrt.const_mul C
    have h₂ := (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul (4 * (p:ℝ) ^ 2))
    have h₃ : Tendsto (fun n : ℕ ↦ C * √(log n / n) + 4 * (p:ℝ) ^ 2 * (n:ℝ)⁻¹)
        atTop (𝓝 0) := by simpa [Function.comp_def] using h₁.add h₂
    apply h₃.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have pn : (0:ℝ) < n := by exact_mod_cast hn
    rw [add_div, sqrt_div (log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)), sqrt_mul pn.le,
      div_eq_mul_inv (4 * (p:ℝ) ^ 2)]
    congr 1; have := sqrt_pos_of_pos pn; field_simp; rw [sq_sqrt pn.le]
  have cq : 0 < q + 1 := by linarith
  have eq : 0 < (q - 1) / ((q + 1) * (2 * (p:ℝ) ^ 2)) := by positivity
  filter_upwards [h.eventually (gt_mem_nhds eq), eventually_gt_atTop 0] with n hn pos x a ha
  intro E
  have pn : (0:ℝ) < n := by exact_mod_cast pos
  have b : (n:ℝ) ≤ 2 * p * #(univ.filter fun i ↦ x i = a) := by exact_mod_cast ha
  have le : (n:ℝ) ≤ 2 * (p:ℝ) ^ 2 * mean x d a := by
    unfold mean; field_simp
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    exact b.trans (le_mul_of_one_le_right (by positivity) hd')
  change E / n < _ at hn
  rw [div_lt_div_iff₀ pn (by positivity)] at hn
  have t : E * (q + 1) < (q - 1) * mean x d a := by
    apply (mul_lt_mul_iff_left₀ (show 0 < 2 * (p:ℝ) ^ 2 by positivity)).mp
    linarith only [hn, mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hq.le)]
  have pos' : 0 < mean x d a := pos_of_mul_pos_right (pn.trans_le le) (by positivity)
  exact ⟨sub_pos.mpr ((mul_lt_mul_iff_right₀ cq).mp (by linarith)), by linarith⟩

open Classical in
private lemma residue_count [Fact p.Prime] (hd : 3 ≤ d) (hp : d < p) {q C : ℝ} (hq : 1 < q) :
    ∀ᶠ n in atTop, ∀ x : Fin n → ZMod p,
      (#(univ.filter fun σ : Pair n d ↦ central C σ x ∧ (∑ i, x i) = 0 ∧
        ∀ a, residue x σ a = 0) : ℝ) * (p : ℝ)^(p-1) ≤
        q^(2*(p * p)) * Fintype.card (Pair n d) := by
  filter_upwards [margins d p (C := C) hd hq] with n err x
  let S := univ.filter fun σ : Pair n d ↦ central C σ x ∧ (∑ i, x i) = 0 ∧
    ∀ a, residue x σ a = 0
  rcases eq_empty_or_nonempty S with empty|⟨σ,hσ⟩
  · change (#S : ℝ) * _ ≤ _; rw [empty, card_empty, Nat.cast_zero, zero_mul]; positivity
  let w := C * √(n * log n)
  have sub : S ⊆ window x d w 0 0 := by
    intro τ hτ
    obtain ⟨h,_,r⟩ := (mem_filter.mp hτ).2
    refine mem_filter.mpr ⟨mem_univ _, fun a b ↦ ?_, fun a ↦ r a⟩
    rw [Nat.cast_zero, mul_zero, add_zero]; exact (h a).2 b
  have hv := reach x (show 2 < p by omega) d hq.le (w := w)
    (fun k hk a r ↦ step_le x d k a r hq.le hk
      (fun b ↦ err x b ((mem_filter.mp hσ).2.1 b).1))
  let f (τ : Pair n d) : Vec p := fun a ↦ residue x τ a
  have e (v : Vec p) : (#S : ℝ) ≤ q^(2*(p * p)) * #(univ.filter (fun τ ↦ f τ = v)) := by
    refine (Nat.cast_le.mpr (card_le_card sub)).trans ((hv v).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Nat.cast_le.mpr (card_le_card (fun τ h ↦ mem_filter.mpr
      ⟨mem_univ _, funext (mem_filter.mp h).2⟩))
  have h := sum_le_sum (s := univ) (fun v _ ↦ e v)
  have sz : Fintype.card (Vec p) = p^(p-1) := by
    rw [Fintype.card_fun, Fintype.card_subtype_compl (· = (0 : ZMod p)), ZMod.card]
    simp
  rw [sum_const, card_univ, sz, nsmul_eq_mul, Nat.cast_pow, mul_comm, ← mul_sum,
    ← Nat.cast_sum, ← card_eq_sum_card_fiberwise (f := f) (fun _ _ ↦ mem_univ _), card_univ] at h
  exact h

private lemma zero_colorings (n p : ℕ) [NeZero p] (hn : 0 < n) (hp : 2 ≤ p) :
    p * #(univ.filter fun x : Fin n → ZMod p ↦ ∑ i, x i = 0) = p^n := by
  have e := ZMod.card_filter_sum_mul_eq_mul_val hp hn (fun _ ↦ 1) 1 (by decide)
    (one_dvd _) (fun _ ↦ one_dvd _) 0
    ⟨fun i ↦ if i = ⟨0, hn⟩ then 1 else 0, by simp⟩
  simpa [← pow_succ', Nat.sub_add_cancel hn] using congrArg (p * ·) e

private lemma slack (p : ℕ) (hp : 0 < p) : ∃ ε : ℝ, 0 < ε ∧
    (1+ε)^(2*(p * p)) * (p + ε)^p ≤ 2 * (p:ℝ)^p := by
  have h : Continuous (fun t : ℝ ↦ (1+t)^(2*(p * p)) * (p+t)^p) := by fun_prop
  have a : ∀ᶠ t : ℝ in 𝓝[>] 0, (1+t)^(2*(p * p)) * (p+t)^p < 2 * (p:ℝ)^p :=
    (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually (gt_mem_nhds
      (by simp only [add_zero, one_pow, one_mul]; linarith [pow_pos (Nat.cast_pos.mpr hp :
        (0:ℝ) < p) p]))
  exact (a.and self_mem_nhdsWithin).exists.imp fun _ h ↦ ⟨h.2, h.1.le⟩

open Classical in
private lemma central_bound [Fact p.Prime] (hd : 3 ≤ d) (hp : d < p) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n in atTop, (∑ σ : Pair n d, #((kernel p σ).filter (central C σ))) ≤
      2 * Fintype.card (Pair n d) := by
  obtain ⟨ε, he, slack⟩ := slack p (Fact.out : p.Prime).pos
  filter_upwards [condition d p hd hp hc he, residue_count (C := C) hd hp
    (show 1 < 1 + ε by linarith), eventually_gt_atTop 0] with n cond res hn
  let S := univ.filter fun x : Fin n → ZMod p ↦ ∑ i, x i = 0
  let A := fun x : Fin n → ZMod p ↦ univ.filter fun σ : Pair n d ↦ central C σ x ∧ x ∈ kernel p σ
  let M := (Fintype.card (Pair n d) : ℝ)
  have pp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have one (x) : (#(A x) : ℝ) * (p:ℝ)^n ≤ p * (2 * M) := by
    apply (mul_le_mul_iff_left₀ (pow_pos pp (p-1))).mp
    refine (mul_le_mul_of_nonneg_right (cond x) (pow_pos pp (p-1)).le).trans ?_
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (res x) (by positivity)).trans ?_
    have eq : (p : ℝ)^p = (p : ℝ) * (p : ℝ)^(p-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
    refine (show _ ≤ 2 * (p:ℝ)^p * M from by
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right slack (Nat.cast_nonneg _)).trans_eq ?_
    rw [eq]; ring
  have eq : ∑ σ : Pair n d, #((kernel p σ).filter (central C σ)) = ∑ x ∈ S, #(A x) := by
    have e : ∑ σ : Pair n d, #((kernel p σ).filter (central C σ)) = ∑ x, #(A x) := by
      simp only [A, filter_filter, card_filter, kernel, mem_filter, mem_univ, true_and]
      rw [sum_comm]; simp [and_comm]
    rw [e]
    refine (sum_subset (subset_univ S) ?_).symm
    intro x _ h
    have ne : ∑ i, x i ≠ 0 := fun e ↦ h (mem_filter.mpr ⟨mem_univ _, e⟩)
    have le := cond x
    simp only [ne, false_and, and_false, filter_false, card_empty, Nat.cast_zero, zero_mul] at le
    exact Nat.cast_eq_zero (R := ℝ) |>.mp (le_antisymm
      ((mul_le_mul_iff_left₀ (pow_pos pp n)).mp (by rw [zero_mul]; exact le)) (Nat.cast_nonneg _))
  rw [eq]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat]
  apply (mul_le_mul_iff_left₀ (pow_pos pp n)).mp
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ _ (fun x _ ↦ one x)).trans_eq ?_
  have e : (p:ℝ) * #S = (p:ℝ)^n := by
    unfold S; exact_mod_cast zero_colorings n p hn (by omega)
  rw [nsmul_eq_mul, ← e]; unfold M; ring

/-- For fixed degree `d ≥ 3` and prime `p > d`, the mean number of kernel vectors over
`ZMod p` in a uniform pairing is at most five for all sufficiently large `n` with `nd` even.
The order threshold can depend on both the degree and the prime. -/
public theorem kernel_bound (d p : ℕ) [Fact p.Prime] (hd : 3 ≤ d) (hp : d < p) :
    ∀ᶠ n in atTop, Even (n * d) →
      (∑ σ : Matching (fun _ : Fin n ↦ d), #(kernel p σ)) ≤
        5 * Fintype.card (Matching (fun _ : Fin n ↦ d)) := by
  classical
  obtain ⟨C, hc, h⟩ := outside d p hd hp
  filter_upwards [h, central_bound hd hp hc] with n out inside he
  have both := Nat.add_le_add inside (out he)
  rw [← sum_add_distrib] at both
  simp_rw [card_filter_add_card_filter_not] at both
  exact both.trans_eq (by rw [← add_mul])

end MathlibExt.Combinatorics.RegularPairing

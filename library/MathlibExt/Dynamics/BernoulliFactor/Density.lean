/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BernoulliFactor.Bridge
public import MathlibExt.Dynamics.BernoulliFactor.Walk
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Excess intensity of the bridges

We bound lost edges by all simple signed return words, retaining the slot labels. In the upper
bound we need only the test probability, not the probability that all the sites are marked.
-/

namespace MathlibExt.Dynamics.BernoulliFactor

open MathlibExt.Dynamics.BernoulliShiftFactorNonamenableAMR11Problem0034Wanted
open MeasureTheory Filter Finset
open scoped Pointwise ENNReal

variable {G : Type} [Group G] {l k : ℕ}
variable (R : Reserve G (Block l k)) (w : (Fin l → Fin 2) → G)

/-- The available edges have marked endpoints and pass the test at the source. -/
@[expose] public def available (x : Config G) : Set (Edge G l) :=
  {e | view e.1 x ∈ R.event ∧ view (e.1 * w e.2) x ∈ R.event ∧ passes R x e}

public lemma measurable_available (e : Edge G l) : MeasurableSet {x | e ∈ available R w x} :=
  (R.measurable_event.preimage (measurable_view _)).inter
    ((R.measurable_event.preimage (measurable_view _)).inter (measurable_passes _ _))

public lemma available_view (g : G) (x : Config G) (e : Edge G l) :
    e ∈ available R w (view g x) ↔ move g e ∈ available R w x := by
  have he : R.bits (view g x) e.1 = R.bits x (g * e.1) := by
    funext a; simp [Reserve.bits, view, mul_assoc]
  simp [available, move, passes, he, mul_assoc]

/-- A supply item at the identity. -/
@[expose] public def supply (i : Fin l → Fin 2) : Set (Config G) :=
  {x | bridge w (available R w x) (1, i)}

public lemma measurable_supply [Countable G] (i : Fin l → Fin 2) : MeasurableSet (supply R w i) :=
  measurable_bridge w (measurable_available _ _) _

public lemma supply_view (g : G) (x : Config G) (i : Fin l → Fin 2) :
    view g x ∈ supply R w i ↔ bridge w (available R w x) (g, i) := by
  simpa [supply, move] using bridge_move w g (available_view R w g x) (1, i)

private lemma test_bound (hl : 0 < l) (F : Finset (Edge G l)) (ht : TwoPerSite F) :
    (twoShiftMeasure G).real {x | ∀ e ∈ F, e ∈ available R w x} ≤ ((1 / 2 : ℝ) ^ k) ^ F.card := by
  let E := {x | ∀ e ∈ F, view e.1 x ∈ R.event}
  have he : MeasurableSet E := by
    unfold E
    simp only [← Set.iInter_ofPred]
    exact MeasurableSet.biInter F.countable_toSet fun e _ =>
      R.measurable_event.preimage (measurable_view _)
  have hf := tests_mass R hl he (fun _ hx _ h e he => (h e.1).mpr (hx e he)) F ht (fun _ h => h)
  refine (measureReal_mono (show {x | ∀ e ∈ F, e ∈ available R w x} ⊆
    E ∩ {x | ∀ e ∈ F, passes R x e} from fun x hx =>
      ⟨fun e h => (hx e h).1, fun e h => (hx e h).2.2⟩)).trans ?_
  rw [hf]
  exact mul_le_of_le_one_left (by positivity) measureReal_le_one

private def lost (i : Fin l → Fin 2) := {x | (1, i) ∈ available R w x ∧ x ∉ supply R w i}

open Classical in
private noncomputable def witness (i : Fin l → Fin 2) (n : ℕ) (p : Fin (n + 1) → Arc l) :
    Set (Config G) :=
  let F := (labels w 1 (List.ofFn p)).toFinset
  {x | (p 0).2 = i ∧ (List.ofFn fun j => step w (p j)).prod = 1 ∧
    F.card = n + 1 ∧ TwoPerSite F ∧ ∀ e ∈ F, e ∈ available R w x}

open Classical in
private lemma word_cost (hl : 0 < l) (n : ℕ) (p : Fin (n + 1) → Arc l) :
    (∑ i, (twoShiftMeasure G).real (witness R w i n p)) ≤
      (if (List.ofFn fun j => step w (p j)).prod = 1 then (1 : ℝ) else 0) *
        ((1 / 2 : ℝ) ^ k) ^ (n + 1) := by
  let i := (p 0).2
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hne => by simp [witness, Ne.symm hne, i] )]
  rcases (witness R w i n p).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, measureReal_empty]; split <;> positivity
  obtain ⟨_, hp, hc, ht, _⟩ := hx
  simp only [hp, ↓reduceIte, one_mul]
  rw [← hc]
  exact le_trans (measureReal_mono (fun _ (h : _ ∈ witness R w i n p) => h.2.2.2.2))
    (test_bound R w hl _ ht)

omit [Group G] in
private lemma loss_sum {I : Type} [Fintype I] (L : I → Set (Config G))
    (A : I → ℕ → Set (Config G)) (h : ∀ i, L i ⊆ ⋃ n, A i n)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (hA : ∀ n, ∑ i, (twoShiftMeasure G).real (A i n) ≤ a ^ (n + 1)) :
    ∑ i, (twoShiftMeasure G).real (L i) ≤ (1 - a)⁻¹ * a := by
  let μ := twoShiftMeasure G
  have he (B : I → Set (Config G)) : ENNReal.ofReal (∑ i, μ.real (B i)) = ∑' i, μ (B i) := by
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
    simp [Measure.real]
  have hs := summable_geometric_of_lt_one ha ha'
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), he, ← tsum_geometric_of_lt_one ha ha',
    ← hs.tsum_mul_right a, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs.mul_right a)]
  refine le_trans (tsum_le_tsum (fun i =>
    (measure_mono (μ := μ) (h i)).trans (measure_iUnion_le (A i)))) ?_
  rw [tsum_comm]
  refine tsum_le_tsum fun n => ?_
  rw [← he (fun i => A i n), ← pow_succ]
  exact ENNReal.ofReal_le_ofReal (hA n)

open Classical in
private lemma loss (hl : 0 < l) (z : ℝ) (hz : 0 ≤ z)
    (hw : ∀ n : ℕ, (∑ p : Fin n → Arc l, if (List.ofFn fun j => step w (p j)).prod = 1
      then (1 : ℝ) else 0) ≤ z ^ n) (ha : z * (1 / 2 : ℝ) ^ k < 1) :
    let a := z * (1 / 2 : ℝ) ^ k
    ∑ i, (twoShiftMeasure G).real (lost R w i) ≤ (1 - a)⁻¹ * a := by
  refine loss_sum (lost R w) (fun i n => ⋃ p, witness R w i n p) ?_ _ (by positivity) ha ?_
  · intro i x hx
    obtain ⟨n, p, hp⟩ := lost_word w hx.1 hx.2
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨p, hp⟩⟩
  · intro n
    refine le_trans (sum_le_sum fun i _ => measureReal_iUnion_fintype_le
      (μ := twoShiftMeasure G) (witness R w i n)) ?_
    rw [sum_comm]
    refine (sum_le_sum (fun p _ => word_cost R w hl n p)).trans ?_
    rw [← sum_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (hw (n + 1)) (by positivity)

open Classical in
private lemma available_mass (hl : 0 < l) (i : Fin l → Fin 2)
    (hi : w i ∉ R.window * R.window⁻¹) :
    (twoShiftMeasure G).real {x | (1, i) ∈ available R w x} =
      (twoShiftMeasure G).real R.event ^ 2 * (1 / 2 : ℝ) ^ k := by
  have hd : Disjoint R.window (w i • R.window) := by
    refine disjoint_left.mpr fun x hx hx' => hi ?_
    obtain ⟨a, ha, rfl⟩ := mem_smul_finset.mp hx'
    simpa [smul_eq_mul] using mul_mem_mul hx (inv_mem_inv ha)
  rw [← R.independent _ hd]
  have hf := tests_mass R hl (R.measurable_event.inter
    (R.measurable_event.preimage (measurable_view (w i))))
    (fun x hx y h => ⟨by simpa using (h 1).mpr (by simpa using hx.1), (h _).mpr hx.2⟩)
    {(1, i)} (by simp [TwoPerSite]) (by simp; tauto)
  rw [show {x | (1, i) ∈ available R w x} = (R.event ∩ view (w i) ⁻¹' R.event) ∩
      {x | ∀ e ∈ ({(1, i)} : Finset (Edge G l)), passes R x e} from by
        ext; simp [available, and_assoc]; tauto]
  simpa only [card_singleton, pow_one] using hf

open Classical in
private lemma excess (hl : 0 < l) (p : ℝ) (hp : 0 < p) (hsmall : p ≤ 1 / 16)
    (hR : 3 / 4 * p ≤ (twoShiftMeasure G).real R.event)
    (hR' : (twoShiftMeasure G).real R.event ≤ p)
    (hwin : R.window.card ^ 2 * p ^ 4 ≤ 1 / 4)
    (hslots : 2 ^ l * (1 / 2 : ℝ) ^ k * p = 16)
    (hw : ∀ g, (∑ i, if w i = g then (1 : ℝ) else 0) ≤ 2 ^ l * p ^ 4)
    (hret : ∀ n : ℕ, (∑ t : Fin n → Arc l, if (List.ofFn fun j => step w (t j)).prod = 1
      then (1 : ℝ) else 0) ≤ (2 * 2 ^ l * p ^ 4) ^ n) :
    2 * (twoShiftMeasure G).real R.event < ∑ i, (twoShiftMeasure G).real (supply R w i) := by
  let D := R.window * R.window⁻¹
  let F := univ.filter fun i => w i ∉ D
  let μ := twoShiftMeasure G
  have hbad : ((univ.filter fun i => w i ∈ D).card : ℝ) ≤ (2 : ℝ) ^ l * (1 / 4) := by
    calc
      _ = ∑ g ∈ D, ∑ i, if w i = g then (1 : ℝ) else 0 := by
        rw [sum_comm]; simp [sum_boole]
      _ ≤ ∑ _g ∈ D, (2 : ℝ) ^ l * p ^ 4 := sum_le_sum (fun g _ => hw g)
      _ = 2 ^ l * (D.card * p ^ 4) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by
        have hc : D.card ≤ R.window.card ^ 2 := card_mul_le.trans (by rw [card_inv, sq])
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hc) (by positivity)).trans (by simpa using hwin)) (by positivity)
  have hcount : 3 / 4 * (2 : ℝ) ^ l ≤ F.card := by
    have hh := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not
      (s := univ) (fun i => w i ∈ D))
    simp only [Nat.cast_add, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat] at hh
    unfold F; linarith
  have he : 6 * p ≤ ∑ i, μ.real {x | (1, i) ∈ available R w x} := by
    calc
      6 * p ≤ 3 / 4 * 2 ^ l * ((3 / 4 * p) ^ 2 * (1 / 2 : ℝ) ^ k) := by
        nlinarith only [hp, congrArg (· * p) hslots]
      _ ≤ F.card * (μ.real R.event ^ 2 * (1 / 2 : ℝ) ^ k) := by gcongr
      _ = ∑ i ∈ F, μ.real {x | (1, i) ∈ available R w x} := by
        rw [sum_eq_card_nsmul (b := μ.real R.event ^ 2 * (1 / 2 : ℝ) ^ k)
          (fun i hi => available_mass R w hl i (mem_filter.mp hi).2), nsmul_eq_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => measureReal_nonneg)
  let a := 2 * 2 ^ l * p ^ 4 * (1 / 2 : ℝ) ^ k
  have ha : a ≤ p := by
    have ha' : a = 32 * p ^ 3 := by dsimp [a]; linear_combination 2 * p ^ 3 * hslots
    rw [ha', pow_succ, ← mul_assoc]
    have h : 32 * p ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left hp.le h
  have ha' : a < 1 := by linarith
  have hloss := loss R w hl _ (by positivity) hret ha'
  have hb : (1 - a)⁻¹ * a ≤ 2 * p := by
    rw [inv_mul_eq_div, div_le_iff₀ (by linarith : 0 < 1 - a)]
    nlinarith
  have hh : ∑ i, μ.real {x | (1, i) ∈ available R w x} ≤
      (∑ i, μ.real (supply R w i)) + ∑ i, μ.real (lost R w i) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    exact fun x hx => (Classical.em (x ∈ supply R w i)).imp id (fun h => ⟨hx, h⟩)
  have hd := hloss.trans hb
  change 2 * μ.real R.event < ∑ i, μ.real (supply R w i)
  change μ.real R.event ≤ p at hR'
  change ∑ i, μ.real (lost R w i) ≤ 2 * p at hd
  linarith

private lemma large_guard (b : ℕ) :
    ∃ r : ℕ, 4 ≤ r ∧ ∀ n : ℕ, n ≤ r + (b * r) * (b * r) * 2 + 1 →
      (n : ℝ) ^ 10 * (1 / 2 : ℝ) ^ r ≤ 1 / 16 := by
  let C := 2 * b ^ 2 + 2
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 20
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).const_mul ((C : ℝ) ^ 10)
  rw [mul_zero] at ht
  obtain ⟨r, hr, hr'⟩ := ((eventually_ge_atTop 4).and
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num)))).exists
  refine ⟨r, hr, fun n hn => ?_⟩
  have hc : n ≤ C * r ^ 2 := by dsimp [C]; nlinarith
  have hc' : (n : ℝ) ≤ C * (r : ℝ) ^ 2 := by exact_mod_cast hc
  calc
    _ ≤ ((C : ℝ) * r ^ 2) ^ 10 * (1 / 2 : ℝ) ^ r := by gcongr
    _ = (C : ℝ) ^ 10 * ((r : ℝ) ^ 20 * (1 / 2 : ℝ) ^ r) := by ring
    _ ≤ _ := hr'.le

/-- For a nonamenable group we can keep more than two labeled bridges per mark in expectation.
The final bit of each marked block has not been used. -/
public theorem exists_excess (hna : ¬ IsAmenable G) :
    ∃ (l k : ℕ) (R : Reserve G (Block l k)) (w : (Fin l → Fin 2) → G),
      0 < (twoShiftMeasure G).real R.event ∧
      2 * (twoShiftMeasure G).real R.event < ∑ i, (twoShiftMeasure G).real (supply R w i) := by
  classical
  have : Infinite G := ⟨fun hf => hna (isAmenable_of_finite G)⟩
  obtain ⟨b, hb, hw⟩ := exists_spread hna
  obtain ⟨r, hr, hsmall⟩ := large_guard b
  obtain ⟨w, h1, h2⟩ := hw r
  let l := b * r
  let k := l - r - 4
  let p := (1 / 2 : ℝ) ^ r
  have hp : 0 < p := by unfold p; positivity
  have hpr : p ≤ 1 / 16 := by
    exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hr).trans (by norm_num)
  have hl : r + 4 ≤ l := by unfold l; nlinarith
  have hlk : l = k + r + 4 := by unfold k; omega
  obtain ⟨R, hcard, hlow, hhigh⟩ := exists_reserve G (Block l k) r (by omega)
  let n := r + Fintype.card (Block l k)
  have hn : n ≤ r + (b * r) * (b * r) * 2 + 1 := by
    simp only [n, Block, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      ← mul_assoc k l 2, ← add_assoc]
    change r + k * l * 2 + 1 ≤ r + l * l * 2 + 1
    gcongr; omega
  have hs : (n : ℝ) ^ 10 * p ≤ 1 / 16 := hsmall n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
  have hs' : (n : ℝ) ^ 4 * p ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 (by decide : 4 ≤ 10)) hp.le).trans hs
  have hR : 3 / 4 * p ≤ (twoShiftMeasure G).real R.event := by
    change p - (n : ℝ) ^ 4 * (4 * p ^ 2) ≤ _ at hlow
    nlinarith only [hlow, mul_le_mul_of_nonneg_right hs' hp.le]
  have hwin : (R.window.card : ℝ) ^ 2 * p ^ 4 ≤ 1 / 4 := by
    have hc : (R.window.card : ℝ) ≤ (n : ℝ) ^ 5 := by exact_mod_cast hcard
    calc
      _ ≤ ((n : ℝ) ^ 5) ^ 2 * p ^ 1 := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hc 2)
          (pow_le_pow_of_le_one hp.le (by linarith) (by decide : 1 ≤ 4))
          (by positivity) (by positivity)
      _ = (n : ℝ) ^ 10 * p := by ring
      _ ≤ _ := hs.trans (by norm_num)
  have hslot : 2 ^ l * (1 / 2 : ℝ) ^ k * p = 16 := by
    unfold p
    rw [hlk, pow_add, pow_add, div_pow, div_pow, one_pow, one_pow]
    field_simp
    norm_num
  have hz : p ^ 4 = (1 / 16 : ℝ) ^ r := by
    unfold p; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine ⟨l, k, R, w, by linarith, excess R w (by omega) p hp hpr hR hhigh hwin hslot ?_ ?_⟩
  · rw [hz]; exact h1
  · rw [hz]; exact h2

end MathlibExt.Dynamics.BernoulliFactor

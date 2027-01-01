/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmenableGroup
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Finite averaging on a nonamenable group

We only apply averaging to multiplicities of walks. These are integers before normalization,
so summing over integer levels of their squares gives the finite coarea argument directly.
-/

namespace MathlibExt.Dynamics.BernoulliFactor

open Finset
open scoped Pointwise symmDiff

variable {G I : Type} [Group G] [Fintype I]

private lemma layers {m n : ℕ} (hm : m ≤ n) :
    (∑ k ∈ range n, if k < m then (1 : ℝ) else 0) = m := by
  rw [sum_boole, show (range n).filter (· < m) = range m from by
    ext; simp [and_iff_right_of_imp (fun h => lt_of_lt_of_le h hm)], card_range]

private lemma layers_sub {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (∑ k ∈ range n, if (k < a ∧ ¬ k < b) ∨ (k < b ∧ ¬ k < a) then (1 : ℝ) else 0) =
      |(a : ℝ) - b| := by
  have aux (u v : ℕ) (hu : u ≤ n) (hv : v ≤ n) (h : v ≤ u) :
      (∑ k ∈ range n, if (k < u ∧ ¬ k < v) ∨ (k < v ∧ ¬ k < u) then (1 : ℝ) else 0) =
        |(u : ℝ) - v| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)), ← layers hu, ← layers hv,
      ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases h₁ : k < v
    · simp [h₁, h₁.trans_le h]
    · simp [h₁]
  rcases le_total b a with h | h
  · exact aux a b ha hb h
  · simpa only [or_comm, abs_sub_comm (b : ℝ) a] using aux b a hb ha h

private def energy (F : Finset G) (f : G → ℕ) : ℝ := ∑ g ∈ F, (f g : ℝ) ^ 2

open Classical in
private lemma coarea (f : G → ℕ) (F T : Finset G) (hf : ∀ g, g ∉ F → f g = 0)
    (s : I → G) (hF : F ⊆ T) (hT : ∀ i, s i • F ⊆ T) (ε : ℝ)
    (hexp : ∀ A : Finset G, ε * A.card ≤ ∑ i, (((s i • A) ∆ A).card : ℝ)) :
    ε * energy F f ≤ ∑ i, ∑ g ∈ T, |(f ((s i)⁻¹ * g) : ℝ) ^ 2 - (f g : ℝ) ^ 2| := by
  let n := F.sup (fun g => f g ^ 2)
  have hn (g : G) : f g ^ 2 ≤ n := by
    by_cases hg : g ∈ F
    · exact le_sup (f := fun g => f g ^ 2) hg
    · simp [hf g hg]
  let A (k : ℕ) := F.filter fun g => k < f g ^ 2
  have memA (k : ℕ) (g : G) : g ∈ A k ↔ k < f g ^ 2 := by
    simp only [A, mem_filter, and_iff_right_iff_imp]
    exact fun h => by_contra fun h' => by simp [hf g h'] at h
  have hsum : energy F f = ∑ k ∈ range n, ((A k).card : ℝ) := by
    simp only [A, ← sum_boole, energy]
    rw [sum_comm]
    exact sum_congr rfl fun g _ => by simp [layers (hn g)]
  rw [hsum, mul_sum]
  refine (sum_le_sum (fun k _ => hexp (A k))).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he (k : ℕ) : (((s i • A k) ∆ A k).card : ℝ) =
      ∑ g ∈ T, if (k < f ((s i)⁻¹ * g) ^ 2 ∧ ¬ k < f g ^ 2) ∨
          (k < f g ^ 2 ∧ ¬ k < f ((s i)⁻¹ * g) ^ 2) then (1 : ℝ) else 0 := by
    rw [sum_boole]
    congr 2
    ext g
    have ht : g ∈ s i • A k ↔ (s i)⁻¹ * g ∈ A k := by
      rw [← mul_mem_smul_finset_iff (s i) (b := (s i)⁻¹ * g), mul_inv_cancel_left]
    have hm (a : G) (h : a ∈ A k) : a ∈ F := (mem_filter.mp h).1
    have sub : g ∈ (s i • A k) ∆ A k → g ∈ T := by
      intro h
      rcases mem_symmDiff.mp h with h | h
      · apply hT i
        simpa using (mul_mem_smul_finset_iff (s i)).mpr (hm _ (ht.mp h.1))
      · exact hF (hm _ h.1)
    rw [mem_filter, ← memA, ← memA, ← ht, ← mem_symmDiff, and_iff_right_of_imp sub]
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun g _ => by simpa using layers_sub (hn ((s i)⁻¹ * g)) (hn g)

private lemma paired_step (x y δ : ℝ) :
    (x + y) ^ 2 + 2 * δ * |x ^ 2 - y ^ 2| ≤ (2 + 2 * δ ^ 2) * (x ^ 2 + y ^ 2) := by
  rcases le_total 0 (x ^ 2 - y ^ 2) with h | h
  · rw [abs_of_nonneg h]
    nlinarith only [sq_nonneg (x - y - δ * (x + y)), sq_nonneg (δ * (x - y))]
  · rw [abs_of_nonpos h]
    nlinarith only [sq_nonneg (x - y + δ * (x + y)), sq_nonneg (δ * (x - y))]

open Classical in
private lemma translate_energy (f : G → ℕ) (F T : Finset G) (hf : ∀ g, g ∉ F → f g = 0)
    (a : G) (ha : a • F ⊆ T) :
    ∑ g ∈ T, (f (a⁻¹ * g) : ℝ) ^ 2 = energy F f := by
  unfold energy
  symm
  refine Eq.trans ?_ (sum_subset ha ?_)
  · refine sum_bijective (a * ·) (Equiv.mulLeft a).bijective
      (fun g => (mul_mem_smul_finset_iff _).symm) fun g _ => ?_
    simp
  · intro g _ hg
    have h : a⁻¹ * g ∉ F := fun h' => hg (by simpa using (mul_mem_smul_finset_iff a).mpr h')
    simp [hf _ h]

private def Bounded (f : G → ℕ) (v : ℝ) : Prop :=
  ∃ F : Finset G, (∀ g, g ∉ F → f g = 0) ∧ energy F f ≤ v

private def act (s : I → G) (f : G → ℕ) (g : G) : ℕ := ∑ i, f ((s i)⁻¹ * g)

private def Contracts (s : I → G) (c : ℝ) : Prop :=
  ∀ (f : G → ℕ) (v : ℝ), Bounded f v → Bounded (act s f) ((Fintype.card I * c) ^ 2 * v)

private def lazyStep (s : I → G) (i : I × Bool) : G := if i.2 then s i.1 else 1

open Classical in
private lemma lazy_contracts (s : I → G) (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1)
    (hexp : ∀ A : Finset G, 4 * Fintype.card I * δ * A.card ≤
      ∑ i, (((s i • A) ∆ A).card : ℝ)) : Contracts (lazyStep s) (Real.sqrt (1 - δ ^ 2)) := by
  rintro f v ⟨F, hf, hv⟩
  let T := F ∪ univ.biUnion fun i => s i • F
  have hF : F ⊆ T := subset_union_left
  have hT (i : I) : s i • F ⊆ T := (subset_biUnion_of_mem (fun i => s i • F)
    (mem_univ i)).trans subset_union_right
  have he (g : G) : act (lazyStep s) f g = ∑ i, (f ((s i)⁻¹ * g) + f g) := by
    simp [act, Fintype.sum_prod_type, lazyStep]
  refine ⟨T, fun g hg => ?_, ?_⟩
  · rw [he]
    refine sum_eq_zero fun i _ => ?_
    have h : (s i)⁻¹ * g ∉ F := fun h' => hg <| hT i <| by
      simpa using (mul_mem_smul_finset_iff (s i)).mpr h'
    simp [hf _ h, hf _ (mt (@hF g) hg)]
  let N : ℝ := Fintype.card I
  let w (i : I) (g : G) := (f ((s i)⁻¹ * g) : ℝ)
  let b (g : G) := (f g : ℝ)
  have hw (i : I) : ∑ g ∈ T, w i g ^ 2 = energy F f := translate_energy f F T hf (s i) (hT i)
  have hb : ∑ g ∈ T, b g ^ 2 = energy F f := by
    simpa [b] using translate_energy f F T hf 1 (by simpa using hF)
  have hδ : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have hn : 0 ≤ N := by unfold N; positivity
  have hco := coarea f F T hf s hF hT (4 * N * δ) hexp
  have hp : ∑ i, ∑ g ∈ T, (w i g + b g) ^ 2 ≤ 4 * N * (1 - δ ^ 2) * energy F f := by
    have hpair := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
      sum_le_sum (s := T) (fun g _ => paired_step (w i g) (b g) δ))
    simp only [sum_add_distrib, ← mul_sum, hw, hb, sum_const, card_univ, nsmul_eq_mul] at hpair
    change 4 * N * δ * energy F f ≤ ∑ i, ∑ g ∈ T, |w i g ^ 2 - b g ^ 2| at hco
    dsimp [N] at hco ⊢
    linarith only [hpair, mul_le_mul_of_nonneg_left hco hd.le]
  calc
    energy T (act (lazyStep s) f) ≤ ∑ g ∈ T, N * ∑ i, (w i g + b g) ^ 2 := by
      refine sum_le_sum fun g _ => ?_
      simpa [he, w, b, N] using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℝ))
        (fun i => w i g + b g)
    _ = N * ∑ i, ∑ g ∈ T, (w i g + b g) ^ 2 := by rw [← mul_sum, sum_comm]
    _ ≤ N * (4 * N * (1 - δ ^ 2) * energy F f) := mul_le_mul_of_nonneg_left hp hn
    _ = (Fintype.card (I × Bool) * Real.sqrt (1 - δ ^ 2)) ^ 2 * energy F f := by
      rw [mul_pow, Real.sq_sqrt hδ]
      simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, N]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (sq_nonneg _)

variable {J : Type} [Fintype J] {s : I → G} {t : J → G} {c d : ℝ}

private lemma Contracts.reindex (h : Contracts s c) (e : J ≃ I)
    (he : ∀ j, t j = s (e j)) : Contracts t c := by
  intro f v hv
  have heq : act t f = act s f := by
    ext g
    exact Fintype.sum_equiv e _ _ fun j => by rw [he]
  rw [heq, Fintype.card_congr e]
  exact h f v hv

private lemma Contracts.mul (h : Contracts s c) (k : Contracts t d) :
    Contracts (fun p : I × J => s p.1 * t p.2) (c * d) := by
  intro f v hv
  have he : act (fun p : I × J => s p.1 * t p.2) f = act s (act t f) := by
    ext g
    simp [act, Fintype.sum_prod_type, mul_assoc]
  rw [he, Fintype.card_prod, Nat.cast_mul,
    show (↑(Fintype.card I) * ↑(Fintype.card J) * (c * d)) ^ 2 * v =
        ((Fintype.card I : ℝ) * c) ^ 2 * ((Fintype.card J * d) ^ 2 * v) by ring]
  exact h _ _ (k _ _ hv)

private lemma Contracts.pow (h : Contracts s c) (n : ℕ) :
    Contracts (fun p : Fin n → I => (List.ofFn fun i => s (p i)).prod) (c ^ n) := by
  induction n with
  | zero =>
    intro f v hv
    have he : act (fun _ : Fin 0 → I => (1 : G)) f = f := by
      ext g; simp [act]
    simpa [he] using hv
  | succ n ih =>
    rw [pow_succ']
    refine (h.mul ih).reindex (Fin.consEquiv (fun _ : Fin (n + 1) => I)).symm ?_
    intro p
    simp [List.ofFn_succ, Fin.tail]

open Classical in
private lemma Contracts.atom (h : Contracts s c) (hc : 0 ≤ c) (g : G) :
    (∑ i, if s i = g then (1 : ℝ) else 0) ≤ Fintype.card I * c := by
  let f : G → ℕ := fun x => if x = 1 then 1 else 0
  have hf : Bounded f 1 := ⟨{1}, by simp [f], by simp [energy, f]⟩
  obtain ⟨F, hF, hsum⟩ := h f 1 hf
  have heq : (∑ i, if s i = g then (1 : ℝ) else 0) = act s f g := by
    simp [act, f, inv_mul_eq_one, eq_comm]
  rw [heq]
  by_cases hg : g ∈ F
  · rw [← sq_le_sq₀ (by positivity) (by positivity)]
    exact (single_le_sum (f := fun x => (act s f x : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) hg).trans (by simpa [energy] using hsum)
  · rw [hF g hg, Nat.cast_zero]
    positivity

private lemma Contracts.signed (h : Contracts s c) (e : I ≃ I) (he : ∀ i, s (e i) = (s i)⁻¹) :
    Contracts (fun p : Bool × I => if p.1 then s p.2 else (s p.2)⁻¹) c := by
  intro f v hv
  obtain ⟨F, hF, hsum⟩ := h f v hv
  have ha (g : G) : act (fun p : Bool × I => if p.1 then s p.2 else (s p.2)⁻¹) f g =
      act s f g + act s f g := by
    simp only [act, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ite_true,
      ite_false]
    congr 1
    exact Fintype.sum_equiv e _ _ fun i => by rw [he]
  refine ⟨F, fun g hg => by rw [ha, hF _ hg, zero_add], ?_⟩
  have htwo (x : ℕ) : ((x : ℝ) + x) ^ 2 = 4 * (x : ℝ) ^ 2 := by ring
  simp only [energy, ha, Nat.cast_add, htwo, ← mul_sum, Fintype.card_prod, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat]
  unfold energy at hsum
  linarith

private lemma base_walk (hna : ¬ IsAmenable G) :
    ∃ (I : Type) (_ : Fintype I) (b : ℕ) (s : I → G) (c : ℝ),
      0 < b ∧ Fintype.card I = 2 ^ b ∧ 0 ≤ c ∧ c < 1 ∧
        Contracts s c ∧ Contracts (fun i => (s i)⁻¹) c := by
  classical
  unfold IsAmenable at hna
  push Not at hna
  obtain ⟨K, ε, hε, hK⟩ := hna
  let L := K ∪ K⁻¹
  let I := Fin (2 ^ L.card)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥L) (β := I)
    (by simpa [I] using (Nat.lt_two_pow_self (n := L.card)).le)
  let s : I → G := Function.extend e Subtype.val (fun _ => 1)
  have hs (x : ↥L) : s (e x) = x := e.injective.extend_apply _ _ x
  let N : ℝ := Fintype.card I
  have hn : 0 < N := by simp [N, I]
  let δ := min (1 / 2) (ε / (4 * N))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hexp (u : I → G) (hu : ∀ x ∈ K, ∃ i, u i = x) (A : Finset G) :
      4 * N * δ * A.card ≤ ∑ i, (((u i • A) ∆ A).card : ℝ) := by
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    obtain ⟨x, hx, hb⟩ := hK A hA
    obtain ⟨i, rfl⟩ := hu x hx
    have hle : 4 * N * δ ≤ ε := (le_div_iff₀' (by positivity : 0 < 4 * N)).mp (min_le_right _ _)
    have hpos : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
    exact ((mul_le_mul_of_nonneg_right hle hpos.le).trans ((le_div_iff₀ hpos).mp hb)).trans
      (single_le_sum (f := fun j => (((u j • A) ∆ A).card : ℝ)) (fun _ _ => by positivity)
        (mem_univ i))
  refine ⟨I × Bool, inferInstance, L.card + 1, lazyStep s, Real.sqrt (1 - δ ^ 2),
    Nat.succ_pos _, by simp [I, pow_succ], Real.sqrt_nonneg _,
    (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith), ?_, ?_⟩
  · exact lazy_contracts s δ hd hd' (hexp _ fun x hx =>
      ⟨e ⟨x, mem_union_left _ hx⟩, hs ⟨x, mem_union_left _ hx⟩⟩)
  · have he : (fun i => (lazyStep s i)⁻¹) = lazyStep (fun i => (s i)⁻¹) := by
      funext i; simp [lazyStep, apply_ite Inv.inv]
    rw [he]
    apply lazy_contracts _ δ hd hd' (hexp _ ?_)
    intro x hx
    let a : ↥L := ⟨x⁻¹, mem_union_right _ (by simpa)⟩
    exact ⟨e a, by rw [hs]; simp [a]⟩

private lemma Contracts.inv_pow (h : Contracts (fun i => (s i)⁻¹) c) (n : ℕ) :
    Contracts (fun p : Fin n → I => (List.ofFn fun i => s (p i)).prod⁻¹) (c ^ n) := by
  induction n with
  | zero =>
    intro f v hv
    have he : act (fun _ : Fin 0 → I => (1 : G)) f = f := by ext g; simp [act]
    simpa [he] using hv
  | succ n ih =>
    rw [pow_succ]
    refine (ih.mul h).reindex ((Fin.consEquiv (fun _ : Fin (n + 1) => I)).symm.trans
      (Equiv.prodComm _ _)) ?_
    intro p
    simp [List.ofFn_succ, Fin.tail]

open Filter

open Classical in
/-- A nonamenable group has a family of finite lists indexed by bit strings, with exponential
bounds both on individual multiplicities and on signed return words. The length of a label grows
only linearly with the exponent. Repetitions in a list count separately. -/
public theorem exists_spread (hna : ¬ IsAmenable G) :
    ∃ b : ℕ, 4 ≤ b ∧ ∀ r : ℕ, ∃ w : (Fin (b * r) → Fin 2) → G,
      (∀ g, (∑ i, if w i = g then (1 : ℝ) else 0) ≤ 2 ^ (b * r) * (1 / 16) ^ r) ∧
      ∀ n : ℕ, (∑ p : Fin n → Bool × (Fin (b * r) → Fin 2),
        if (List.ofFn fun j => if (p j).1 then w (p j).2 else (w (p j).2)⁻¹).prod = 1
        then (1 : ℝ) else 0) ≤ (2 * 2 ^ (b * r) * (1 / 16) ^ r) ^ n := by
  obtain ⟨I, hI, b, s, c, hb, hi, hc, hc', hs, hs'⟩ := base_walk hna
  obtain ⟨k, hk, hk'⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num)))).exists
  refine ⟨2 * b * k, by nlinarith, fun r => ?_⟩
  let J := Fin (k * r) → I
  let S := Fin (2 * b * k * r) → Fin 2
  let e : S ≃ J × J := Fintype.equivOfCardEq (by
    simp only [S, J, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, hi, ← pow_mul,
      ← pow_add]
    congr 1; ring)
  let u (p : J) := (List.ofFn fun i => s (p i)).prod
  let w (i : S) := u (e i).1 * (u (e i).2)⁻¹
  let a := c ^ (k * r) * c ^ (k * r)
  have hw : Contracts w a := ((hs.pow (k * r)).mul (Contracts.inv_pow hs' (k * r))).reindex e
    (fun _ => rfl)
  have ha : 0 ≤ a := by unfold a; positivity
  have hle : a ≤ (1 / 16 : ℝ) ^ r := by
    rw [show a = (c ^ k * c ^ k) ^ r by rw [mul_pow, ← pow_mul]]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [show 0 ≤ c ^ k by positivity]
  let swap := (e.trans (Equiv.prodComm J J)).trans e.symm
  have his (i : S) : w (swap i) = (w i)⁻¹ := by simp [w, swap]
  refine ⟨w, fun g => (hw.atom ha g).trans ?_, fun n =>
    (((hw.signed swap his).pow n).atom (pow_nonneg ha n) 1).trans ?_⟩
  · simp only [S, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
  · simp only [S, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    gcongr

end MathlibExt.Dynamics.BernoulliFactor

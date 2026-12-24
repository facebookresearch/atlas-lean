/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitOpenShopDelaysWeightedDefs
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Nat.Size
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to the two-machine unit open shop with delays and weighted completion time

The budget is the sum of the delay contributions and the minimum weighted cost of first
starts on two machines. A price for each first-start slot certifies the minimum, so all
separations must be tight. Each pair of heavier jobs has the same first start and blocks
both machines at a prescribed second start. The remaining jobs rotate around the occurrences
of each variable. Three false literals would require three machines at one clause's time.

The reduction starts from monotone 3-SAT. Its window has four slots per occurrence and its
number of anchors is quadratic in the window width, regardless of the variable labels.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopDelaysWeighted

open UnitFlowShopDelaysWeighted (UnitFlowShopDelaysWeightedInstance)
open BitstringEncoding Cslib.Complexity.PolynomialEncoding Cslib.Logic.LegacyPL
open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible monotoneThreeSatDec)

/-! ### The weighted lower bound -/

private abbrev Jobs (n : ℕ) := Fin n × Fin 2

private def weight (b t : ℕ) := 2 + 2 * (b - t)

-- The prices of first starts are strictly convex on the anchor prefix, affine on the
-- remaining window, and zero outside. The last step has slope -1 instead of -2.
private def price (b n t : ℕ) := (b - t) ^ 2 + (n - t) + (n - 1 - t)

private theorem price_bound {b n t s : ℕ} (ht : t < n) :
    weight b t * t + price b n t ≤ weight b t * s + price b n s ∧
    (weight b t * t + price b n t = weight b t * s + price b n s →
      (t < b ∧ s = t) ∨ (b ≤ t ∧ b ≤ s ∧ s < n)) := by
  have h : (b - t) ^ 2 + 2 * (b - t) * t + ((b - t) - (b - s)) ^ 2 +
      ((b - s) - (b - t)) ^ 2 ≤ (b - s) ^ 2 + 2 * (b - t) * s := by
    by_cases h₁ : b ≤ t
    · simp [Nat.sub_eq_zero_of_le h₁]
    rcases le_total (b - t) (b - s) with h₂ | h₂
    · rw [Nat.sub_eq_zero_of_le h₂]
      have ha : b - s + s = b := by omega
      have hc : b - t + t = b := by omega
      have hd : b - s - (b - t) + (b - t) = b - s := by omega
      nlinarith [congrArg (fun x => (b - t) * x) (ha.trans hc.symm),
        congrArg (fun x => x ^ 2) hd, congrArg (fun x => (b - t) * x) hd]
    · rw [Nat.sub_eq_zero_of_le h₂]
      have hd : b - t - (b - s) + (b - s) = b - t := by omega
      have he : b - t + t ≤ b - s + s := by omega
      nlinarith [Nat.mul_le_mul_left (b - t) he, congrArg (fun x => x ^ 2) hd,
        congrArg (fun x => (b - s) * x) hd, congrArg (fun x => (b - t) * x) hd]
  simp only [weight, price, add_mul]
  constructor
  · omega
  intro he
  have h₁ : b - t - (b - s) = 0 := eq_zero_of_pow_eq_zero (n := 2) (by omega)
  have h₂ : b - s - (b - t) = 0 := eq_zero_of_pow_eq_zero (n := 2) (by omega)
  omega

private theorem price_le {b n : ℕ} (hb : b ≤ n) (s : Jobs n → ℕ) (m : Jobs n → Fin 2)
    (hinj : Function.Injective fun j => (s j, m j)) :
    ∑ j, price b n (s j) ≤ ∑ j : Jobs n, price b n j.1 := by
  let P := fun p : ℕ × Fin 2 => price b n p.1
  let f := fun j : Jobs n => (s j, m j)
  let g := fun j : Jobs n => (j.1.val, j.2)
  have hg : Function.Injective g := by
    intro i j h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Prod.mk.inj h).2
  let S := Finset.univ.image f
  let T := Finset.univ.image g
  change ∑ j, P (f j) ≤ ∑ j, P (g j)
  rw [← Finset.sum_image hinj.injOn, ← Finset.sum_image hg.injOn]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ := T))
    (fun _ _ _ => Nat.zero_le _)).trans_eq (Finset.sum_subset Finset.subset_union_right ?_).symm
  intro x _ hx
  have he : n ≤ x.1 := by
    by_contra! h
    exact hx (Finset.mem_image.mpr ⟨(⟨x.1, h⟩, x.2), Finset.mem_univ _, rfl⟩)
  simp [P, price, Nat.sub_eq_zero_of_le (hb.trans he), Nat.sub_eq_zero_of_le he,
    Nat.sub_eq_zero_of_le (show n - 1 ≤ x.1 by omega)]

-- Job (t,k) has nominal first start t. Its delay is d t k, independently of its order.
private def pack (b n : ℕ) (d : ℕ → ℕ → ℕ) : UnitFlowShopDelaysWeightedInstance :=
  (List.ofFn fun i : Fin (n * 2) => (d (i.val / 2) (i.val % 2), weight b (i.val / 2)),
    ∑ j : Jobs n, weight b j.1 * (j.1.val + 2 + d j.1 j.2))

private def index (b n : ℕ) (d : ℕ → ℕ → ℕ) : Jobs n ≃ Fin (pack b n d).1.length :=
  finProdFinEquiv.trans (finCongr List.length_ofFn.symm)

private theorem get_index (b n : ℕ) (d : ℕ → ℕ → ℕ) (j : Jobs n) :
    (pack b n d).1.get (index b n d j) = (d j.1 j.2, weight b j.1) := by
  have hi : (index b n d j).val = j.2.val + 2 * j.1.val := rfl
  simp only [pack, List.get_eq_getElem, List.getElem_ofFn]
  change (d ((index b n d j).val / 2) ((index b n d j).val % 2),
    weight b ((index b n d j).val / 2)) = _
  rw [show (index b n d j).val / 2 = j.1.val by omega,
    show (index b n d j).val % 2 = j.2.val by omega]

private def Fits {n : ℕ} (s : Jobs n → ℕ) : Prop :=
  ∀ i j k, s i = s j → s i = s k → i = j ∨ i = k ∨ j = k

private theorem fits_of_inj {n : ℕ} {s : Jobs n → ℕ} {m : Jobs n → Fin 2}
    (h : Function.Injective fun i => (s i, m i)) : Fits s := by
  intro i j k hij hik
  have hm : m i = m j ∨ m i = m k ∨ m j = m k := by omega
  exact hm.imp (fun e => h (Prod.ext hij e)) fun h' =>
    h'.imp (fun e => h (Prod.ext hik e)) (fun e => h (Prod.ext (hij.symm.trans hik) e))

private theorem pack_sound {b n : ℕ} (hb : b ≤ n) {d : ℕ → ℕ → ℕ}
    (h : UnitOpenShopDelaysWeightedFeasible (pack b n d)) :
    ∃ s : Jobs n → ℕ, Fits s ∧ Fits (fun j => s j + 1 + d j.1 j.2) ∧
      ∀ j, (j.1.val < b ∧ s j = j.1.val) ∨ (b ≤ j.1.val ∧ b ≤ s j ∧ s j < n) := by
  obtain ⟨σ, ⟨⟨hinj, _⟩, hsep⟩, hcost⟩ := h
  let e := index b n d
  let m (j : Jobs n) : Fin 2 := if σ 0 (e j) ≤ σ 1 (e j) then 0 else 1
  let s (j : Jobs n) := σ (m j) (e j)
  let v (j : Jobs n) := max (σ 0 (e j)) (σ 1 (e j))
  have hs (j : Jobs n) : s j + 1 + d j.1 j.2 ≤ v j ∧ v j = σ (1 - m j) (e j) := by
    have hj := hsep (e j)
    simp only [e, get_index] at hj
    unfold s v m e
    split <;> simp only [show (1 : Fin 2) - 0 = 1 by decide, sub_self] <;> omega
  have hi : Function.Injective fun j => (s j, m j) := by
    intro i j hij
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hij
    unfold s at h₁
    rw [h₂] at h₁
    exact e.injective (hinj _ h₁)
  have hv : Function.Injective fun j => (v j, 1 - m j) := by
    intro i j hij
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hij
    rw [(hs i).2, (hs j).2, h₂] at h₁
    exact e.injective (hinj _ h₁)
  rw [← e.sum_comp] at hcost
  simp only [e, get_index] at hcost
  let A (j : Jobs n) := weight b j.1 * (j.1.val + 2 + d j.1 j.2) + price b n j.1
  let C (j : Jobs n) := weight b j.1 * (v j + 1) + price b n (s j)
  have hle (j : Jobs n) (_ : j ∈ Finset.univ) : A j ≤ C j := by
    have h₁ := (price_bound (b := b) (s := s j) j.1.isLt).1
    have h₂ := Nat.mul_le_mul_left (weight b j.1) (hs j).1
    unfold A C
    simp only [mul_add, mul_one] at h₂ ⊢
    omega
  have he : ∑ j, A j = ∑ j, C j := by
    refine le_antisymm (Finset.sum_le_sum hle) ?_
    unfold A C
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact Nat.add_le_add hcost (price_le hb s m hi)
  have hj (j : Jobs n) := (Finset.sum_eq_sum_iff_of_le hle).mp he j (Finset.mem_univ _)
  have tight (j : Jobs n) : s j + 1 + d j.1 j.2 = v j ∧
      ((j.1.val < b ∧ s j = j.1.val) ∨ (b ≤ j.1.val ∧ b ≤ s j ∧ s j < n)) := by
    have h₁ := hj j
    obtain ⟨h₂, h₃⟩ := price_bound (b := b) (s := s j) j.1.isLt
    have h₄ := Nat.mul_le_mul_left (weight b j.1) (hs j).1
    simp only [A, C, mul_add, mul_one] at h₁ h₄
    refine ⟨Nat.eq_of_mul_eq_mul_left (show 0 < weight b j.1 by unfold weight; omega) ?_, h₃ ?_⟩
    · simp only [mul_add, mul_one]; omega
    · omega
  refine ⟨s, fits_of_inj hi, ?_, fun j => (tight j).2⟩
  simp_rw [fun j => (tight j).1]
  exact fits_of_inj hv

private theorem pack_complete {b n : ℕ} {d : ℕ → ℕ → ℕ}
    (q : Jobs n → Jobs n) (hq : Function.Injective q)
    (hw : ∀ j, weight b j.1 = weight b (q j).1)
    (hv : Function.Injective fun j => ((q j).1.val + 1 + d j.1 j.2, (q j).2))
    (hl : ∀ j, n ≤ (q j).1.val + 1 + d j.1 j.2) :
    UnitOpenShopDelaysWeightedFeasible (pack b n d) := by
  let e := index b n d
  let s (j : Jobs n) := (q j).1.val
  let v (j : Jobs n) := s j + 1 + d j.1 j.2
  let τ (k : Fin 2) (j : Jobs n) := if k = (q j).2 then s j else v j
  have h₁ (j : Jobs n) : s j < n := (q j).1.isLt
  have h₂ (j : Jobs n) : n ≤ v j := hl j
  have ht (j : Jobs n) : (τ 0 j = s j ∧ τ 1 j = v j) ∨ (τ 0 j = v j ∧ τ 1 j = s j) := by
    unfold τ
    split_ifs <;> omega
  have hτ (k : Fin 2) : Function.Injective (τ k) := by
    intro i j he
    unfold τ at he
    split_ifs at he with hi hj hj
    · exact hq (Prod.ext (Fin.ext he) (hi.symm.trans hj))
    · have := h₁ i; have := h₂ j; omega
    · have := h₁ j; have := h₂ i; omega
    · exact hv (Prod.ext he (show (q i).2 = (q j).2 by omega))
  refine ⟨fun k j => τ k (e.symm j), ⟨⟨fun k => (hτ k).comp e.symm.injective, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i k l h
    have := ht (e.symm i)
    have := h₁ (e.symm i)
    have := h₂ (e.symm i)
    fin_cases k <;> fin_cases l <;> simp at h ⊢ <;> omega
  · intro i j h
    exact (List.not_mem_nil h).elim
  · intro i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp only [e, get_index, Equiv.symm_apply_apply]
    rcases ht j with ⟨a, c⟩ | ⟨a, c⟩ <;> rw [a, c] <;> simp [v]
  · rw [← e.sum_comp]
    simp only [e, get_index, Equiv.symm_apply_apply]
    have hmax (j : Jobs n) : max (τ 0 j) (τ 1 j) = v j := by
      have := h₁ j; have := h₂ j; have := ht j; omega
    simp_rw [hmax]
    have he := (Equiv.ofBijective q (Finite.injective_iff_bijective.mp hq)).sum_comp
      (fun j => weight b j.1 * j.1.val)
    change ∑ j, weight b (q j).1 * (q j).1.val = _ at he
    simp_rw [← hw] at he
    change _ ≤ ∑ j : Jobs n, weight b j.1 * (j.1.val + 2 + d j.1 j.2)
    simp only [v, s, mul_add, mul_one, Finset.sum_add_distrib, he, mul_two]
    omega

/-! ### Blocking unwanted second starts

For each offset below `b` reserve a pair of anchors. A permitted offset moves both anchors
out of the way. In the last `w` first-start slots one lane consists of pins: these jobs must
start in their nominal slot but can take either machine, leaving one place for a moving job.
-/

private def lag (b w : ℕ) (off : ℕ → ℕ → ℕ) (ok : ℕ → Bool) (t k : ℕ) :=
  if decide (t < b) then b + w + (if ok t then b else 0) - 1
  else w + off (t - b) k - 1

private def Two (w : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i < w, ∀ j < w, ∀ k < w, f i = f j → f i = f k → i = j ∨ i = k ∨ j = k

private def Placement (w : ℕ) (off : ℕ → ℕ → ℕ) (ok : ℕ → Bool) (p : ℕ → ℕ) : Prop :=
  (∀ i < w, p i < w ∧ ok (off i 0 + p i) = true) ∧
  (∀ i < w, ∀ j < w, p i = p j → i = j) ∧ Two w (fun i => off i 0 + p i)

private theorem extract {b w : ℕ} {off : ℕ → ℕ → ℕ} {ok : ℕ → Bool}
    (hb : ∀ i < w, ∀ k < 2, off i k + w ≤ b)
    (hp : ∀ i < w, ∀ s < w, ok (off i 1 + s) = true → s = i)
    (h : UnitOpenShopDelaysWeightedFeasible (pack b (b + w) (lag b w off ok))) :
    ∃ p, Placement w off ok p := by
  by_cases hz : w = 0
  · exact ⟨id, by simp [Placement, Two, hz]⟩
  obtain ⟨s, hs, hv, hw⟩ := pack_sound (Nat.le_add_right b w) h
  let job (i k : ℕ) : Jobs (b + w) :=
    (⟨if i < w then b + i else 0, by split <;> omega⟩, ⟨k % 2, by omega⟩)
  let v (j : Jobs (b + w)) := s j + 1 + lag b w off ok j.1 j.2
  let x (i k : ℕ) := s (job i k) - b
  have hj (i k : ℕ) (hi : i < w) (hk : k < 2) :
      (job i k).1.val = b + i ∧ (job i k).2.val = k := by simp [job, hi, Nat.mod_eq_of_lt hk]
  have props (i k : ℕ) (hi : i < w) (hk : k < 2) :
      x i k < w ∧ s (job i k) = b + x i k ∧
      v (job i k) = b + w + (off i k + x i k) ∧ ok (off i k + x i k) = true := by
    obtain ⟨h₁, h₂⟩ := hj i k hi hk
    have hw' := hw (job i k)
    have hx : x i k < w ∧ s (job i k) = b + x i k := by unfold x; omega
    have he : v (job i k) = b + w + (off i k + x i k) := by
      simp only [v, lag, h₁, h₂, Nat.add_sub_cancel_left, decide_eq_true_eq,
        show ¬b + i < b by omega, ↓reduceIte]
      omega
    refine ⟨hx.1, hx.2, he, ?_⟩
    let r := off i k + x i k
    have hr : r < b := by have := hb i hi k hk; unfold r; omega
    by_contra! hno
    let a (l : Fin 2) : Jobs (b + w) := (⟨r, by omega⟩, l)
    have ha (l : Fin 2) : v (job i k) = v (a l) := by
      have h₃ := hw (a l)
      change (r < b ∧ s (a l) = r) ∨ (b ≤ r ∧ _) at h₃
      rw [he]
      change _ = s (a l) + 1 + lag b w off ok r l
      have hnr : ok r = false := by simpa [r] using hno
      simp only [lag, hr, decide_true, hnr, Bool.false_eq_true, ↓reduceIte]
      unfold r at *
      omega
    have hne (l : Fin 2) (e : job i k = a l) : False := by
      have : (job i k).1.val = r := congrArg (fun j => j.1.val) e
      omega
    rcases hv (job i k) (a 0) (a 1) (ha 0) (ha 1) with e | e | e
    · exact hne _ e
    · exact hne _ e
    · exact zero_ne_one (congrArg Prod.snd e : (0 : Fin 2) = 1)
  refine ⟨fun i => x i 0, fun i hi => ⟨(props i 0 hi (by decide)).1,
    (props i 0 hi (by decide)).2.2.2⟩, ?_, ?_⟩
  · intro i hi j hj' hij
    let r := x i 0
    have hi' := props i 0 hi (by decide)
    have hj'' := props j 0 hj' (by decide)
    have hr : r < w := hi'.1
    have ha := props r 1 hr (by decide)
    have he := hp r hr _ ha.1 ha.2.2.2
    have hn (t : ℕ) : job t 0 ≠ job r 1 := fun e =>
      zero_ne_one (congrArg Prod.snd e : (0 : Fin 2) = 1)
    change x i 0 = x j 0 at hij
    have e := hs (job i 0) (job j 0) (job r 1) (by omega) (by unfold r at *; omega)
    have h₁ := (hj i 0 hi (by decide)).1
    have h₂ := (hj j 0 hj' (by decide)).1
    rw [(e.resolve_right (not_or.mpr ⟨hn i, hn j⟩))] at h₁
    omega
  · intro i hi j hj' k hk hij hik
    have eq (t : ℕ) (ht : t < w) := (props t 0 ht (by decide)).2.2.1
    have inj (t u : ℕ) (ht : t < w) (hu : u < w) (e : job t 0 = job u 0) : t = u := by
      have a := (hj t 0 ht (by decide)).1
      rw [e, (hj u 0 hu (by decide)).1] at a
      omega
    have e := hv (job i 0) (job j 0) (job k 0)
      ((eq i hi).trans ((congrArg (b + w + ·) hij).trans (eq j hj').symm))
      ((eq i hi).trans ((congrArg (b + w + ·) hik).trans (eq k hk).symm))
    exact e.imp (inj _ _ hi hj') (Or.imp (inj _ _ hi hk) (inj _ _ hj' hk))

private theorem place {b w : ℕ} {off : ℕ → ℕ → ℕ} {ok : ℕ → Bool} {p : ℕ → ℕ}
    (hb : ∀ i < w, ∀ k < 2, off i k + w ≤ b)
    (hp : ∀ i < w, ok (off i 1 + i) = true)
    (hp' : ∀ i < w, ∀ j < w, ∀ k < 2, ∀ s < w,
      off i 1 + i = off j k + s → k = 1 ∧ i = j)
    (h : Placement w off ok p) :
    UnitOpenShopDelaysWeightedFeasible (pack b (b + w) (lag b w off ok)) := by
  classical
  obtain ⟨h₁, h₂, h₃⟩ := h
  let f (i : ℕ) := off i 0 + p i
  -- Two jobs with the same second start take opposite machines.
  let color (i : ℕ) : Fin 2 := if ∃ j < i, f j = f i then 1 else 0
  have hc (i j : ℕ) (hi : i < w) (hj : j < w) (he : f i = f j) (hm : color i = color j) :
      i = j := by
    wlog hle : i ≤ j generalizing i j
    · exact (this j i hj hi he.symm hm.symm (by omega)).symm
    by_contra hne
    have hlt : i < j := by omega
    have hx : ∃ k < j, f k = f j := ⟨i, hlt, he⟩
    have hy : ¬∃ k < i, f k = f i := by
      rintro ⟨k, hk, ek⟩
      have := h₃ i hi j hj k (hk.trans hi) he ek.symm
      omega
    simp [color, hx, hy] at hm
  let other (i : ℕ) : Fin 2 := if ∃ j < w, p j = i ∧ color j = 0 then 1 else 0
  have ho (i : ℕ) (hi : i < w) : color i ≠ other (p i) := by
    unfold other
    split
    · rename_i he
      obtain ⟨j, hj, e, h0⟩ := he
      rw [← h₂ _ hj _ hi e, h0]; decide
    · rename_i hn
      exact fun e => hn ⟨i, hi, rfl, e⟩
  let a (i : ℕ) (k : Fin 2) := if k = 0 then p i else i
  let c (i : ℕ) (k : Fin 2) := if k = 0 then color i else other i
  have ha (i : ℕ) (hi : i < w) (k : Fin 2) : a i k < w ∧
      ok (off i k + a i k) = true ∧ off i k + a i k < b := by
    have he : a i k < w ∧ ok (off i k + a i k) = true := by
      fin_cases k
      · exact h₁ i hi
      · exact ⟨hi, hp i hi⟩
    exact ⟨he.1, he.2, (Nat.add_lt_add_left he.1 _).trans_le (hb i hi k k.isLt)⟩
  have inj (i j : ℕ) (hi : i < w) (hj : j < w) (k l : Fin 2) (hm : c i k = c j l)
      (he : a i k = a j l ∨ off i k + a i k = off j l + a j l) : i = j ∧ k = l := by
    fin_cases k <;> fin_cases l <;>
      simp only [a, c, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
        and_true, and_false] at hm he ⊢
    · exact he.elim (h₂ i hi j hj) fun e => hc i j hi hj e hm
    · rcases he with rfl | he
      · exact ho i hi hm
      · exact absurd (hp' j hj i hi 0 (by decide) _ (h₁ i hi).1 he.symm).1 (by decide)
    · rcases he with rfl | he
      · exact ho j hj hm.symm
      · exact absurd (hp' i hi j hj 0 (by decide) _ (h₁ j hj).1 he).1 (by decide)
    · exact he.elim id fun e => (hp' i hi j hj 1 (by decide) j hj e).2
  let q (j : Jobs (b + w)) : Jobs (b + w) :=
    if h : j.1.val < b then j else (⟨b + a (j.1.val - b) j.2, by
      have := (ha (j.1.val - b) (by omega) j.2).1; omega⟩, c (j.1.val - b) j.2)
  let v (j : Jobs (b + w)) := (q j).1.val + 1 + lag b w off ok j.1 j.2
  have front (j : Jobs (b + w)) (hj : j.1.val < b) : q j = j ∧
      v j = b + w + ((if ok j.1.val then b else 0) + j.1.val) := by
    simp only [v, q, ↓reduceDIte, lag, hj, decide_true, ↓reduceIte, true_and]
    omega
  have back (j : Jobs (b + w)) (hj : ¬j.1.val < b) :
      b ≤ (q j).1.val ∧ ∃ r < b, ok r = true ∧ v j = b + w + r := by
    have hi : j.1.val - b < w := by omega
    obtain ⟨_, hu, hr⟩ := ha _ hi j.2
    refine ⟨?_, _, hr, hu, ?_⟩ <;>
      simp only [v, q, ↓reduceDIte, lag, hj, decide_false, Bool.false_eq_true, ↓reduceIte] <;>
      omega
  have disj (i j : Jobs (b + w)) (hi : i.1.val < b) (hj : ¬j.1.val < b) :
      (q i).1.val ≠ (q j).1.val ∧ v i ≠ v j := by
    obtain ⟨hqi, hei⟩ := front i hi
    obtain ⟨hqj, r, hr, hu, hej⟩ := back j hj
    rw [hqi, hei, hej]
    split
    · omega
    · rename_i hno
      exact ⟨by omega, fun e => hno (by rwa [show i.1.val = r by omega])⟩
  have distinct (i j : Jobs (b + w)) (hm : (q i).2 = (q j).2)
      (he : (q i).1.val = (q j).1.val ∨ v i = v j) : i = j := by
    by_cases hi : i.1.val < b <;> by_cases hj : j.1.val < b
    · rw [(front i hi).1, (front j hj).1] at hm he
      rw [(front i hi).2, (front j hj).2] at he
      exact Prod.ext (Fin.ext (show i.1.val = j.1.val by split_ifs at he <;> omega)) hm
    · exact (not_or.mpr (disj i j hi hj) he).elim
    · exact (not_or.mpr (disj j i hj hi) (he.imp Eq.symm Eq.symm)).elim
    · simp only [v, q, ↓reduceDIte, hi, hj, ↓reduceIte, lag, decide_false,
        Bool.false_eq_true] at hm he
      obtain ⟨hij, hkl⟩ := inj (i.1.val - b) (j.1.val - b) (by omega) (by omega) i.2 j.2 hm
        (by omega)
      exact Prod.ext (Fin.ext (show i.1.val = j.1.val by omega)) hkl
  refine pack_complete q (fun i j e => distinct i j (congrArg Prod.snd e)
    (.inl (congrArg (fun x => x.1.val) e))) ?_
    (fun i j e => distinct i j (Prod.mk.inj e).2 (.inr (Prod.mk.inj e).1)) ?_
  · intro j
    by_cases hj : j.1.val < b
    · rw [(front j hj).1]
    · have := (back j hj).1; unfold weight; omega
  · intro j
    change b + w ≤ v j
    by_cases hj : j.1.val < b
    · rw [(front j hj).2]; omega
    · obtain ⟨_, _, _, _, he⟩ := back j hj; omega

/-! ### The cycle of occurrences of one variable -/

private def count (φ : CNF) := 3 * φ.length

private def lit (φ : CNF) (i : ℕ) := (φ.getD (i / 3) []).getD (i % 3) (0, false)

private def rank (n i j : ℕ) := if decide (i < j) then j else n + j

private def follows (φ : CNF) (i j : ℕ) :=
  decide ((lit φ i).1 = (lit φ j).1) && (List.range (count φ)).all fun k =>
    !decide ((lit φ i).1 = (lit φ k).1) || !decide (rank (count φ) i k < rank (count φ) i j)

private def after (φ : CNF) (i : ℕ) :=
  ((List.range (count φ)).map fun j => if follows φ i j then j else 0).sum

private theorem after_spec (φ : CNF) (i : ℕ) (hi : i < count φ) :
    after φ i < count φ ∧ (lit φ i).1 = (lit φ (after φ i)).1 ∧
    ∀ j < count φ, (lit φ i).1 = (lit φ j).1 →
      rank (count φ) i (after φ i) ≤ rank (count φ) i j := by
  classical
  let n := count φ
  have ex : ∃ r, ∃ j < n, (lit φ i).1 = (lit φ j).1 ∧ rank n i j = r :=
    ⟨_, i, hi, rfl, rfl⟩
  obtain ⟨j, hj, hx, hr⟩ := Nat.find_spec ex
  have hmin (k : ℕ) (hk : k < n) (e : (lit φ i).1 = (lit φ k).1) : rank n i j ≤ rank n i k :=
    hr.trans_le (Nat.find_min' ex ⟨k, hk, e, rfl⟩)
  have hf (k : ℕ) : follows φ i k = true ↔ (lit φ i).1 = (lit φ k).1 ∧
      ∀ l < n, (lit φ i).1 = (lit φ l).1 → rank n i k ≤ rank n i l := by
    simp [follows, n, or_iff_not_imp_left]
  have ha : after φ i = j := by
    unfold after
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_eq_single j]
    · simp [(hf j).mpr ⟨hx, hmin⟩]
    · intro k hk hne
      have hk' := Finset.mem_range.mp hk
      rw [ite_eq_right]
      rintro h
      obtain ⟨e, he⟩ := (hf k).mp h
      have h₁ := he j hj hx
      have h₂ := hmin k hk' e
      simp only [rank, decide_eq_true_eq] at h₁ h₂
      change k < n at hk'
      split_ifs at h₁ h₂ <;> omega
    · exact fun h => (h (Finset.mem_range.mpr hj)).elim
  rw [ha]
  exact ⟨hj, hx, hmin⟩

private theorem after_inj (φ : CNF) (i j : ℕ) (hi : i < count φ) (hj : j < count φ)
    (e : after φ i = after φ j) : i = j := by
  obtain ⟨ha, he, hm⟩ := after_spec φ i hi
  obtain ⟨_, he', hm'⟩ := after_spec φ j hj
  rw [← e] at he' hm'
  have h₁ := hm j hj (he.trans he'.symm)
  have h₂ := hm' i hi (he'.trans he.symm)
  simp only [rank, decide_eq_true_eq] at h₁ h₂
  split_ifs at h₁ h₂ <;> omega

private theorem propagate (φ : CNF) (P : ℕ → Prop)
    (step : ∀ i < count φ, P i → P (after φ i)) (i j : ℕ)
    (hi : i < count φ) (hj : j < count φ) (e : (lit φ i).1 = (lit φ j).1) (h : P i) :
    P j := by
  by_cases he : i = j
  · rwa [← he]
  obtain ⟨ha, hx, hm⟩ := after_spec φ i hi
  have hl := hm j hj e
  by_cases he' : after φ i = j
  · exact he' ▸ step i hi h
  exact propagate φ P step (after φ i) j ha hj (hx.symm.trans e) (step i hi h)
termination_by rank (count φ) i j - i
decreasing_by
  simp only [rank, decide_eq_true_eq] at hl ⊢
  split_ifs at hl ⊢ <;> omega

/-! ### Delays and permitted second starts

Cell `i` has slots `4i` through `4i+3`. Only `4i` and `4i+1+i%3` move. Name them `a` and `b`
in the order giving the literal its value at false and true respectively. Moving the literal
from `a` to `b` displaces a spacer to the next occurrence's `a`. The other two slots stay put.
-/

private def width (φ : CNF) := 4 * count φ

private def a (φ : CNF) (i : ℕ) := 4 * i + if (lit φ i).2 then 0 else 1 + i % 3

private def b (φ : CNF) (i : ℕ) := 4 * i + if (lit φ i).2 then 1 + i % 3 else 0

private theorem cell (φ : CNF) (i : ℕ) :
    a φ i / 4 = i ∧ b φ i / 4 = i ∧ a φ i ≠ b φ i := by
  unfold a b
  split <;> omega

private def move (φ : CNF) (t : ℕ) :=
  if decide (t = a φ (t / 4)) then b φ (t / 4)
  else if decide (t = b φ (t / 4)) then a φ (after φ (t / 4)) else t

-- A private zone for each pin, each spacer and each unused slot, but one shared zone for
-- the three literal jobs of a clause. The offset within it is relative to the cell's origin.
private def zone (φ : CNF) (t k : ℕ) :=
  if decide (k = 1) then 3 * t + 2
  else if decide (t = a φ (t / 4)) then 3 * (t / 4 / 3) else 3 * t + 1

private def offset (φ : CNF) (t k : ℕ) :=
  (2 * width φ + 1) * zone φ t k + (width φ - 4 * (t / 4))

private def anchors (φ : CNF) := (2 * width φ + 1) * (3 * width φ + 1)

private def permit (φ : CNF) (r : ℕ) :=
  (List.range (width φ)).any fun t =>
    decide (r = offset φ t 1 + t) || decide (r = offset φ t 0 + t) ||
      decide (r = offset φ t 0 + move φ t)

private def shop (φ : CNF) := pack (anchors φ) (anchors φ + width φ)
  (lag (anchors φ) (width φ) (offset φ) (permit φ))

private theorem permit_iff (φ : CNF) (r : ℕ) : permit φ r = true ↔
    ∃ t < width φ, (r = offset φ t 1 + t ∨ r = offset φ t 0 + t) ∨
      r = offset φ t 0 + move φ t := by simp [permit]

private theorem move_lt (φ : CNF) (t : ℕ) (ht : t < width φ) : move φ t < width φ := by
  unfold width at *
  have := cell φ (t / 4)
  have := cell φ (after φ (t / 4))
  have := (after_spec φ (t / 4) (by omega)).1
  unfold move
  split_ifs <;> omega

private theorem offset_bound (φ : CNF) (t : ℕ) (ht : t < width φ) (k : ℕ) :
    offset φ t k + width φ ≤ anchors φ := by
  have hz : zone φ t k + 1 ≤ 3 * width φ + 1 := by unfold zone; split_ifs <;> omega
  have hm := Nat.mul_le_mul_left (2 * width φ + 1) hz
  rw [mul_add, mul_one] at hm
  unfold offset anchors
  omega

private theorem same_zone {φ : CNF} {t u k l s r : ℕ} (ht : t < width φ) (hu : u < width φ)
    (hs : s < width φ) (hr : r < width φ)
    (e : offset φ t k + s = offset φ u l + r) :
    zone φ t k = zone φ u l ∧ s + 4 * (u / 4) = r + 4 * (t / 4) := by
  unfold offset at e
  have h (x y : ℕ) (hxy : x < y) : (2 * width φ + 1) * x + (2 * width φ + 1) ≤
      (2 * width φ + 1) * y := by
    simpa [mul_add] using Nat.mul_le_mul_left (2 * width φ + 1) (show x + 1 ≤ y from hxy)
  have he : zone φ t k = zone φ u l := by
    rcases lt_trichotomy (zone φ t k) (zone φ u l) with hlt | he | hlt
    · have := h _ _ hlt; omega
    · exact he
    · have := h _ _ hlt; omega
  rw [he] at e
  exact ⟨he, by omega⟩

private theorem pin_zone {φ : CNF} {t u k s r : ℕ} (ht : t < width φ) (hu : u < width φ)
    (hs : s < width φ) (hr : r < width φ) (e : offset φ t 1 + s = offset φ u k + r) :
    k = 1 ∧ t = u ∧ s = r := by
  obtain ⟨hz, he⟩ := same_zone ht hu hs hr e
  simp only [zone, decide_eq_true_eq, ↓reduceIte] at hz
  split_ifs at hz <;> omega

private theorem pin_fixed (φ : CNF) (t : ℕ) (ht : t < width φ) (s : ℕ) (hs : s < width φ)
    (h : permit φ (offset φ t 1 + s) = true) : s = t := by
  obtain ⟨u, hu, (e | e) | e⟩ := (permit_iff _ _).mp h
  · obtain ⟨_, rfl, rfl⟩ := pin_zone ht hu hs hu e; rfl
  · have := pin_zone ht hu hs hu e; omega
  · have := pin_zone ht hu hs (move_lt φ u hu) e; omega

private theorem shop_iff (φ : CNF) : UnitOpenShopDelaysWeightedFeasible (shop φ) ↔
    ∃ p, Placement (width φ) (offset φ) (permit φ) p := by
  refine ⟨extract (fun t ht k _ => offset_bound φ t ht k) (pin_fixed φ), ?_⟩
  rintro ⟨p, hp⟩
  exact place (fun t ht k _ => offset_bound φ t ht k)
    (fun t ht => (permit_iff φ _).mpr ⟨t, ht, .inl (.inl rfl)⟩)
    (fun _ hi _ hj _ _ _ hs e => (pin_zone hi hj hi hs e).imp_right And.left) hp

private theorem active_zone {φ : CNF} {t u s r : ℕ} (ht : t < width φ) (hu : u < width φ)
    (hs : s < width φ) (hr : r < width φ) (e : offset φ t 0 + s = offset φ u 0 + r) :
    (t = u ∧ s = r) ∨ (t = a φ (t / 4) ∧ u = a φ (u / 4) ∧ t / 4 / 3 = u / 4 / 3 ∧
      s + 4 * (u / 4) = r + 4 * (t / 4)) := by
  obtain ⟨hz, he⟩ := same_zone ht hu hs hr e
  simp only [zone, decide_eq_true_eq, Nat.zero_ne_one, ↓reduceIte] at hz
  split_ifs at hz <;> omega

private theorem move_a (φ : CNF) (i : ℕ) : move φ (a φ i) = b φ i := by
  simp [move, (cell φ i).1]

private theorem move_b (φ : CNF) (i : ℕ) : move φ (b φ i) = a φ (after φ i) := by
  simp [move, (cell φ i).2.1, (cell φ i).2.2.symm]

private theorem slots {φ : CNF} {i : ℕ} (hi : i < count φ) :
    a φ i < width φ ∧ b φ i < width φ := by
  have := cell φ i
  unfold width
  omega

private theorem choices {φ : CNF} {p : ℕ → ℕ}
    (h : Placement (width φ) (offset φ) (permit φ) p) (t : ℕ) (ht : t < width φ) :
    p t = t ∨ p t = move φ t := by
  have admissible (u : ℕ) (hu : u < width φ) : p u = u ∨ p u = move φ u ∨
      u = a φ (u / 4) ∧ p u / 4 = u / 4 := by
    obtain ⟨hs, he⟩ := h.1 u hu
    obtain ⟨v, hv, (e | e) | e⟩ := (permit_iff _ _).mp he
    · have := pin_zone hv hu hv hs e.symm; omega
    · rcases active_zone hu hv hs hv e with ⟨rfl, h₀⟩ | ⟨h₁, _, _, h₂⟩
      · exact .inl h₀
      · exact .inr (.inr ⟨h₁, by omega⟩)
    · rcases active_zone hu hv hs (move_lt φ v hv) e with ⟨e₁, e₂⟩ | ⟨h₁, e₁, _, h₂⟩
      · exact .inr (.inl (e₁ ▸ e₂))
      · have hm : move φ v = b φ (v / 4) := by
          simp only [move, decide_eq_true_eq, ite_eq_left e₁]
        rw [hm] at h₂
        have := (cell φ (v / 4)).2.1
        exact .inr (.inr ⟨h₁, by omega⟩)
  rcases admissible t ht with e | e | ⟨ha, he⟩
  · exact .inl e
  · exact .inr e
  have hm : move φ t = b φ (t / 4) := by
    simp only [move, decide_eq_true_eq, ite_eq_left ha]
  rw [hm]
  by_cases h₁ : p t = a φ (p t / 4)
  · rw [he] at h₁; exact .inl (h₁.trans ha.symm)
  by_cases h₂ : p t = b φ (p t / 4)
  · rw [he] at h₂; exact .inr h₂
  have ht' := (h.1 t ht).1
  have hf : move φ (p t) = p t := by simp [move, h₁, h₂]
  have hp : p (p t) = p t := by
    simpa [hf, h₁] using admissible (p t) ht'
  exact .inl (h.2.1 _ ht' _ ht hp)

-- Each moving job goes to a distinct slot of the same variable. This holds even for
-- repeated occurrences in the same clause.
private theorem move_var (φ : CNF) (t : ℕ) (ht : t < width φ) :
    (lit φ (move φ t / 4)).1 = (lit φ (t / 4)).1 := by
  have hi : t / 4 < count φ := by unfold width at ht; omega
  unfold move
  split
  · rw [(cell φ _).2.1]
  split
  · rw [(cell φ _).1]; exact (after_spec φ _ hi).2.1.symm
  rfl

private theorem move_inj (φ : CNF) (t u : ℕ) (ht : t < width φ) (hu : u < width φ)
    (he : move φ t = move φ u) : t = u := by
  have ha (i : ℕ) (hi : i < count φ) (x : ℕ) (hx : x < width φ)
      (h : move φ x = a φ (after φ i)) : x = b φ i := by
    have hx' : x / 4 < count φ := by unfold width at hx; omega
    have eq := congrArg (· / 4) h
    rw [(cell φ _).1] at eq
    simp only [move, decide_eq_true_eq] at eq h
    split_ifs at eq h with h₁ h₂
    · rw [(cell φ _).2.1] at eq
      rw [eq] at h
      exact ((cell φ _).2.2 h.symm).elim
    · rw [(cell φ _).1] at eq
      exact h₂.trans (congrArg _ (after_inj φ _ _ hx' hi eq))
    · exact (h₁ (by rwa [eq])).elim
  have hb (i x : ℕ) (h : move φ x = b φ i) : x = a φ i := by
    have eq := congrArg (· / 4) h
    rw [(cell φ _).2.1] at eq
    simp only [move, decide_eq_true_eq] at eq h
    split_ifs at eq h with h₁ h₂
    · rw [(cell φ _).2.1] at eq; rwa [← eq]
    · rw [(cell φ _).1] at eq
      rw [eq] at h
      exact ((cell φ _).2.2 h).elim
    · exact (h₂ (by rwa [eq])).elim
  have hi : t / 4 < count φ := by unfold width at ht; omega
  have hj : u / 4 < count φ := by unfold width at hu; omega
  by_cases e : t = a φ (t / 4)
  · exact e.trans (hb _ _ (he.symm.trans ((congrArg (move φ) e).trans (move_a _ _)))).symm
  by_cases f : t = b φ (t / 4)
  · exact f.trans (ha _ hi _ hu (he.symm.trans ((congrArg (move φ) f).trans (move_b _ _)))).symm
  by_cases g : u = a φ (u / 4)
  · exact (hb _ _ (he.trans ((congrArg (move φ) g).trans (move_a _ _)))).trans g.symm
  by_cases h : u = b φ (u / 4)
  · exact (ha _ hj _ ht (he.trans ((congrArg (move φ) h).trans (move_b _ _)))).trans h.symm
  simpa [move, e, f, g, h] using he

/-! ### Clause capacity and satisfiability -/

private def Satisfies (φ : CNF) (x : ℕ → Bool) : Prop :=
  ∀ c < φ.length, ∃ i < count φ, i / 3 = c ∧ x (lit φ i).1 = (lit φ i).2

private def value (φ : CNF) (x : ℕ → Bool) (i : ℕ) :=
  if x (lit φ i).1 = (lit φ i).2 then 1 + i % 3 else 0

private theorem value_eq (φ : CNF) (x : ℕ → Bool) (i : ℕ) :
    (if x (lit φ i).1 then b φ i else a φ i) = 4 * i + value φ x i := by
  cases hx : x (lit φ i).1 <;> cases hl : (lit φ i).2 <;> simp [value, a, b, hx, hl]

private theorem two_iff {φ : CNF} {x : ℕ → Bool} {p : ℕ → ℕ}
    (hp : ∀ i < width φ, p i < width φ)
    (hx : ∀ i < count φ, p (a φ i) = 4 * i + value φ x i) :
    Two (width φ) (fun t => offset φ t 0 + p t) ↔ Satisfies φ x := by
  constructor
  · intro h c hc
    by_contra! hn
    have eq (i : ℕ) (hi : i < count φ) (e : i / 3 = c) :
        offset φ (a φ i) 0 + p (a φ i) = (2 * width φ + 1) * (3 * c) + width φ := by
      have hl : a φ i < width φ := (slots hi).1
      have hd := (cell φ i).1
      simp only [offset, zone, hd, e, decide_eq_true_eq, Nat.zero_ne_one, ↓reduceIte, hx i hi,
        value, hn i hi e]
      omega
    have h₀ : 3 * c < count φ := by unfold count; omega
    have h₁ : 3 * c + 1 < count φ := by unfold count; omega
    have h₂ : 3 * c + 2 < count φ := by unfold count; omega
    have e₀ := eq _ h₀ (by omega)
    have e₁ := eq _ h₁ (by omega)
    have e₂ := eq _ h₂ (by omega)
    have he := h _ (slots h₀).1 _ (slots h₁).1 _ (slots h₂).1 (e₀.trans e₁.symm)
      (e₀.trans e₂.symm)
    have := cell φ (3 * c)
    have := cell φ (3 * c + 1)
    have := cell φ (3 * c + 2)
    omega
  · intro h i hi j hj k hk hij hik
    have pair (t u : ℕ) (ht : t < width φ) (hu : u < width φ) (hne : t ≠ u)
        (e : offset φ t 0 + p t = offset φ u 0 + p u) :
        t / 4 ≠ u / 4 ∧ t / 4 / 3 = u / 4 / 3 ∧ value φ x (t / 4) = 0 ∧
        value φ x (u / 4) = 0 := by
      obtain ⟨ht', hu', he, hs⟩ := (active_zone ht hu (hp t ht) (hp u hu) e).resolve_left
        (fun h => hne h.1)
      have ht₀ : t / 4 < count φ := by unfold width at ht; omega
      have hu₀ : u / 4 < count φ := by unfold width at hu; omega
      have h₁ := (congrArg p ht').trans (hx _ ht₀)
      have h₂ := (congrArg p hu').trans (hx _ hu₀)
      have h₃ : t / 4 ≠ u / 4 := fun heq => hne (ht'.trans ((congrArg _ heq).trans hu'.symm))
      unfold value at h₁ h₂ ⊢
      split_ifs at h₁ h₂ ⊢ <;> omega
    by_contra! hn
    obtain ⟨h₁, e₁, h₄, h₅⟩ := pair i j hi hj hn.1 hij
    obtain ⟨h₂, e₂, _, h₆⟩ := pair i k hi hk hn.2.1 hik
    have h₃ := (pair j k hj hk hn.2.2 (hij.symm.trans hik)).1
    obtain ⟨r, _, hr, he⟩ := h (i / 4 / 3) (by unfold width count at hi; omega)
    have hv : value φ x r ≠ 0 := by simp [value, he]
    have : r = i / 4 ∨ r = j / 4 ∨ r = k / 4 := by omega
    rcases this with rfl | rfl | rfl <;> contradiction

private theorem placement_iff (φ : CNF) :
    UnitOpenShopDelaysWeightedFeasible (shop φ) ↔ ∃ x, Satisfies φ x := by
  classical
  rw [shop_iff]
  constructor
  · rintro ⟨p, hp⟩
    let P (i : ℕ) := p (a φ i) = b φ i
    have step (i : ℕ) (hi : i < count φ) (h : P i) : P (after φ i) := by
      have ha := (after_spec φ i hi).1
      have e := choices hp _ (slots hi).2
      rw [move_b] at e
      have hne := (cell φ i).2.2
      have he := e.resolve_left fun e' => hne (hp.2.1 _ (slots hi).1 _ (slots hi).2
        (Eq.trans h e'.symm))
      have hnext := choices hp _ (slots ha).1
      rw [move_a] at hnext
      apply hnext.resolve_left
      intro hstay
      have e' := hp.2.1 _ (slots hi).2 _ (slots ha).1 (he.trans hstay.symm)
      have hcell := congrArg (· / 4) e'
      rw [(cell φ i).2.1, (cell φ _).1] at hcell
      exact hne (by rw [← hcell] at e'; exact e'.symm)
    let x (v : ℕ) := decide (∃ i < count φ, (lit φ i).1 = v ∧ P i)
    refine ⟨x, (two_iff (fun i hi => (hp.1 i hi).1) ?_).mp hp.2.2⟩
    intro i hi
    rw [← value_eq]
    have hx : x (lit φ i).1 = true ↔ P i := by
      simp only [x, decide_eq_true_eq]
      exact ⟨fun ⟨j, hj, he, h⟩ => propagate φ P step j i hj hi he h,
        fun h => ⟨i, hi, rfl, h⟩⟩
    split
    · exact hx.mp ‹_›
    · have he := choices hp _ (slots hi).1
      rw [move_a] at he
      exact he.resolve_right (mt hx.mpr ‹_›)
  · rintro ⟨x, hx⟩
    let y (t : ℕ) := x (lit φ (t / 4)).1
    let p (t : ℕ) := if y t then move φ t else t
    have hp (t : ℕ) (ht : t < width φ) : p t < width φ ∧ permit φ (offset φ t 0 + p t) = true := by
      unfold p
      split
      · exact ⟨move_lt φ t ht, (permit_iff _ _).mpr ⟨t, ht, .inr rfl⟩⟩
      · exact ⟨ht, (permit_iff _ _).mpr ⟨t, ht, .inl (.inr rfl)⟩⟩
    have hy (t : ℕ) (ht : t < width φ) : y (p t) = y t := by
      unfold p
      split
      · exact congrArg x (move_var φ t ht)
      · rfl
    refine ⟨p, hp, ?_, (two_iff (fun i hi => (hp i hi).1) ?_).mpr hx⟩
    · intro t ht u hu he
      have e := (hy t ht).symm.trans ((congrArg y he).trans (hy u hu))
      unfold p at he
      rw [e] at he
      split at he
      · exact move_inj φ t u ht hu he
      · exact he
    · intro i _
      simp only [p, y, (cell φ i).1, move_a, value_eq]

private def valid (i : MonotoneThreeSatInstance) :=
  i.2.all fun c => decide (c.length = 3) && (c.all fun l => decide (l.1 < i.1)) &&
    ((c.all fun l => l.2) || (c.all fun l => !l.2))

private theorem valid_iff (i : MonotoneThreeSatInstance) :
    valid i = true ↔ MonotoneThreeSat.WellFormed i := by
  simp [valid, MonotoneThreeSat.WellFormed, and_assoc]

private theorem feasible_iff {i : MonotoneThreeSatInstance} (h : MonotoneThreeSat.WellFormed i) :
    MonotoneThreeSatFeasible i ↔ UnitOpenShopDelaysWeightedFeasible (shop i.2) := by
  rw [placement_iff]
  have lookup (j : ℕ) (hj : j < i.2.length) (k : ℕ) (hk : k < i.2[j].length) :
      lit i.2 (3 * j + k) = i.2[j][k] := by
    have hlen := (h _ (List.getElem_mem hj)).1
    simp [lit, show (3 * j + k) / 3 = j by omega, show (3 * j + k) % 3 = k by omega,
      List.getD_eq_getElem?_getD, hj, hk]
  constructor
  · rintro ⟨l, _, hl⟩
    refine ⟨fun v => l.getD v false, fun j hj => ?_⟩
    obtain ⟨z, hz, he⟩ := CNFClause.satisfies_def.mp (hl _ (List.getElem_mem hj))
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have := (h _ (List.getElem_mem hj)).1
    exact ⟨3 * j + k, by unfold count; omega, by omega, by rw [lookup j hj k hk]; exact he⟩
  · rintro ⟨x, hx⟩
    refine ⟨List.ofFn fun j : Fin i.1 => x j, List.length_ofFn, fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨r, _, hr, he⟩ := hx j hj
    obtain ⟨hlen, hvar, _⟩ := h _ (List.getElem_mem hj)
    have hk : r % 3 < i.2[j].length := by omega
    have e := lookup j hj _ hk
    rw [show 3 * j + r % 3 = r by omega] at e
    rw [e] at he
    refine CNFClause.satisfies_def.mpr ⟨_, List.getElem_mem hk, ?_⟩
    simpa [List.getD_eq_getElem?_getD, hvar _ (List.getElem_mem hk)] using he

private def noShop : UnitFlowShopDelaysWeightedInstance := ([(0, 1)], 0)

private theorem noShop_infeasible : ¬UnitOpenShopDelaysWeightedFeasible noShop := by
  rintro ⟨σ, _, h⟩
  let j : Fin noShop.1.length := ⟨0, by decide⟩
  have hle := (Finset.single_le_sum (f := fun i => (noShop.1.get i).2 *
    (max (σ 0 i) (σ 1 i) + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans h
  change 1 * (max (σ 0 j) (σ 1 j) + 1) ≤ 0 at hle
  omega

private def transform (i : MonotoneThreeSatInstance) := if valid i then shop i.2 else noShop

/-! ### Polynomial time on the binary encoding -/

open Computability FrameLoop StreamScan

-- As in NumericalMatchingWithTargetSums, read an indexed frame or the given default.
private theorem polyGet {α : Type} [BitstringEncoding α] (d : α) :
    PolyRaw (fun p : List α × ℕ => p.1.getD p.2 d) := by
  refine ⟨fun s => if frameLt (afterFrame s) (firstFrame s) then
    frameAt (afterFrame s) (firstFrame s) else bitEncode d,
    polyIte (polyFrameLt polyAfterFrame polyFirstFrame)
      (polyFrameAt polyAfterFrame polyFirstFrame)
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _), ?_⟩
  rintro ⟨l, k⟩
  have hb : undelimitBlocks (bitEncode l) = some (l.map bitEncode) := by
    rw [PolyRaw.encode_list, undelimitBlocks_flatten_delimit]
  rw [PolyRaw.encode_pair]
  simp only [firstFrame_delimit, afterFrame_delimit, frameLt_decode (bitDecode_bitEncode l)]
  change (if decide (decodeNat (encodeNat k) < l.length) then
    frameAt (encodeNat k) (bitEncode l) else bitEncode d) = _
  rw [decode_encodeNat]
  by_cases hk : k < l.length
  · simp [hk, frameAt, hb, decode_encodeNat]
  · simp [hk]

private theorem polySum : PolyRaw fun l : List ℕ => l.sum := by
  have hl (c : ℕ) (l : List ℕ) : (l.foldl (· + ·) c).size ≤ c.size + (bitEncode l).length := by
    induction l generalizing c with
    | nil => simp
    | cons a l ih =>
      have hadd : (c + a).size ≤ c.size + a.size + 1 := by
        rw [Nat.size_le, pow_succ]
        have hc := (Nat.lt_size_self c).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.le_add_right c.size a.size))
        have ha := (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.le_add_left a.size c.size))
        omega
      have h := ih (c + a)
      simp only [List.foldl_cons, PolyRaw.encode_cons, List.length_append,
        length_delimit, BinaryNatEncoding.length_bitEncode]
      omega
  have hadd : PolyRaw fun p : ℕ × ℕ => p.1 + p.2 := BinaryNatArith.natAdd_raw
  have h := PolyRaw.foldl hadd Polynomial.X fun c l => by
    simp only [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    exact (hl c l).trans (by omega)
  exact ((PolyRaw.pair (PolyRaw.const 0) PolyRaw.id).comp h).congr fun l => by
    simp [List.sum_eq_foldl]

section Combinators

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem eqP {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp PolyRaw.natEq

private theorem ltP {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp PolyRaw.natLt

private theorem modP {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a := (hf.pair hg).comp BinaryNatArith.natMod_raw

private theorem notP {f : α → Bool} (hf : PolyRaw f) : PolyRaw fun a => !f a :=
  PolyRaw.boolOp (fun b _ => !b) hf hf

private theorem allP {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw fun p : α × β => f p.1 p.2) : PolyRaw fun a => (l a).all (f a) := by
  have h := PolyRaw.listFlatMap (f := fun a b => if f a b then [] else [0]) hl
    (PolyRaw.ite hf PolyRaw.nil (PolyRaw.const [0]))
  refine (eqP (h.comp PolyRaw.length) (PolyRaw.const 0)).congr fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff, List.all_eq_true]
  simp

private theorem anyP {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw fun p : α × β => f p.1 p.2) : PolyRaw fun a => (l a).any (f a) := by
  refine (notP (allP (f := fun a b => !f a b) hl (notP hf))).congr fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp

end Combinators

private theorem polyValid : PolyRaw valid := by
  unfold valid
  apply allP PolyRaw.snd
  refine PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·)
    (eqP (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const 3)) ?_) ?_
  · apply allP PolyRaw.snd
    exact ltP (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))
  · apply PolyRaw.boolOp (· || ·)
    · apply allP PolyRaw.snd
      exact PolyRaw.snd.comp PolyRaw.snd
    · apply allP PolyRaw.snd
      exact notP (PolyRaw.snd.comp PolyRaw.snd)

private theorem polyCount : PolyRaw count := (PolyRaw.const 3).natMul PolyRaw.length

private theorem polyWidth : PolyRaw width := (PolyRaw.const 4).natMul polyCount

private theorem polyCountRange : PolyRaw fun φ => List.range (count φ) :=
  polyCount.range (Polynomial.C 3 * Polynomial.X) fun φ => by
    simpa [count] using Nat.mul_le_mul_left 3 (PolyRaw.length_le_encode_list φ)

private theorem polyWidthRange : PolyRaw fun φ => List.range (width φ) :=
  polyWidth.range (Polynomial.C 4 * (Polynomial.C 3 * Polynomial.X)) fun φ => by
    simp only [width, count, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have := PolyRaw.length_le_encode_list φ
    omega

section Components

variable {α : Type} [BitstringEncoding α] {φ : α → CNF} {i j k : α → ℕ}

private theorem litP (h : PolyRaw φ) (hi : PolyRaw i) : PolyRaw fun x => lit (φ x) (i x) :=
  (((h.pair (hi.natDiv (PolyRaw.const 3))).comp (polyGet [])).pair
    (modP hi (PolyRaw.const 3))).comp (polyGet (0, false))

private theorem rankP (h : PolyRaw φ) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw fun x => rank (count (φ x)) (i x) (j x) :=
  PolyRaw.ite (ltP hi hj) hj ((h.comp polyCount).natAdd hj)

private theorem followsP (h : PolyRaw φ) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw fun x => follows (φ x) (i x) (j x) := by
  have hv := (litP h hi).comp PolyRaw.fst
  unfold follows
  apply PolyRaw.boolOp (· && ·) (eqP hv ((litP h hj).comp PolyRaw.fst))
  apply allP (h.comp polyCountRange)
  exact PolyRaw.boolOp (· || ·) (notP (eqP (PolyRaw.fst.comp hv)
    ((litP (PolyRaw.fst.comp h) PolyRaw.snd).comp PolyRaw.fst)))
    (notP (ltP (rankP (PolyRaw.fst.comp h) (PolyRaw.fst.comp hi) PolyRaw.snd)
      (PolyRaw.fst.comp (rankP h hi hj))))

private theorem afterP (h : PolyRaw φ) (hi : PolyRaw i) :
    PolyRaw fun x => after (φ x) (i x) := by
  unfold after
  refine PolyRaw.comp ?_ polySum
  apply PolyRaw.listMap (h.comp polyCountRange)
  exact PolyRaw.ite (followsP (PolyRaw.fst.comp h) (PolyRaw.fst.comp hi) PolyRaw.snd)
    PolyRaw.snd (PolyRaw.const 0)

private theorem aP (h : PolyRaw φ) (hi : PolyRaw i) : PolyRaw fun x => a (φ x) (i x) :=
  ((PolyRaw.const 4).natMul hi).natAdd (PolyRaw.ite ((litP h hi).comp PolyRaw.snd)
    (PolyRaw.const 0) ((PolyRaw.const 1).natAdd (modP hi (PolyRaw.const 3))))

private theorem bP (h : PolyRaw φ) (hi : PolyRaw i) : PolyRaw fun x => b (φ x) (i x) :=
  ((PolyRaw.const 4).natMul hi).natAdd (PolyRaw.ite ((litP h hi).comp PolyRaw.snd)
    ((PolyRaw.const 1).natAdd (modP hi (PolyRaw.const 3))) (PolyRaw.const 0))

private theorem moveP (h : PolyRaw φ) (hi : PolyRaw i) :
    PolyRaw fun x => move (φ x) (i x) := by
  have hc := hi.natDiv (PolyRaw.const 4)
  exact PolyRaw.ite (eqP hi (aP h hc)) (bP h hc)
    (PolyRaw.ite (eqP hi (bP h hc)) (aP h (afterP h hc)) hi)

private theorem offsetP (h : PolyRaw φ) (hi : PolyRaw i) (hk : PolyRaw k) :
    PolyRaw fun x => offset (φ x) (i x) (k x) := by
  have hc := hi.natDiv (PolyRaw.const 4)
  have hz : PolyRaw fun x => zone (φ x) (i x) (k x) :=
    PolyRaw.ite (eqP hk (PolyRaw.const 1)) (((PolyRaw.const 3).natMul hi).natAdd (PolyRaw.const 2))
      (PolyRaw.ite (eqP hi (aP h hc)) ((PolyRaw.const 3).natMul (hc.natDiv (PolyRaw.const 3)))
        (((PolyRaw.const 3).natMul hi).natAdd (PolyRaw.const 1)))
  have hw := h.comp polyWidth
  exact ((((PolyRaw.const 2).natMul hw).natAdd (PolyRaw.const 1)).natMul hz).natAdd
    (hw.natSub ((PolyRaw.const 4).natMul hc))

private theorem permitP (h : PolyRaw φ) (hi : PolyRaw i) :
    PolyRaw fun x => permit (φ x) (i x) := by
  unfold permit
  apply anyP (h.comp polyWidthRange)
  have hr : PolyRaw fun x : α × ℕ => i x.1 := PolyRaw.fst.comp hi
  have hf : PolyRaw fun x : α × ℕ => φ x.1 := PolyRaw.fst.comp h
  have h₀ := offsetP hf PolyRaw.snd (PolyRaw.const 0)
  exact PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· || ·)
    (eqP hr ((offsetP hf PolyRaw.snd (PolyRaw.const 1)).natAdd PolyRaw.snd))
    (eqP hr (h₀.natAdd PolyRaw.snd))) (eqP hr (h₀.natAdd (moveP hf PolyRaw.snd)))

private theorem polyAnchors : PolyRaw anchors :=
  (((PolyRaw.const 2).natMul polyWidth).natAdd (PolyRaw.const 1)).natMul
    (((PolyRaw.const 3).natMul polyWidth).natAdd (PolyRaw.const 1))

private theorem lagP (h : PolyRaw φ) (hi : PolyRaw i) (hk : PolyRaw k) :
    PolyRaw fun x =>
      lag (anchors (φ x)) (width (φ x)) (offset (φ x)) (permit (φ x)) (i x) (k x) := by
  have hb := h.comp polyAnchors
  have hw := h.comp polyWidth
  exact PolyRaw.ite (ltP hi hb)
    (((hb.natAdd hw).natAdd (PolyRaw.ite (permitP h hi) hb (PolyRaw.const 0))).natSub
      (PolyRaw.const 1))
    ((hw.natAdd (offsetP h (hi.natSub hb) hk)).natSub (PolyRaw.const 1))

private theorem weightP (h : PolyRaw φ) (hi : PolyRaw i) :
    PolyRaw fun x => weight (anchors (φ x)) (i x) :=
  (PolyRaw.const 2).natAdd ((PolyRaw.const 2).natMul ((h.comp polyAnchors).natSub hi))

end Components

private theorem polyShop : PolyRaw shop := by
  let n (φ : CNF) := anchors φ + width φ
  let d (φ : CNF) := lag (anchors φ) (width φ) (offset φ) (permit φ)
  have hn : PolyRaw n := polyAnchors.natAdd polyWidth
  let w := Polynomial.C 12 * (Polynomial.X : Polynomial ℕ)
  let q := (Polynomial.C 2 * w + 1) * (Polynomial.C 3 * w + 1) + w
  have bound (φ : CNF) : n φ ≤ q.eval (bitEncode φ).length := by
    simp only [n, anchors, q, w, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    have hw : width φ ≤ 12 * (bitEncode φ).length := by
      have := PolyRaw.length_le_encode_list φ
      unfold width count
      omega
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) hw
  have hr := hn.range q bound
  have hr' := (hn.natMul (PolyRaw.const 2)).range (q * Polynomial.C 2) fun φ => by
    simpa using Nat.mul_le_mul_right 2 (bound φ)
  have ht : PolyRaw fun x : CNF × ℕ => x.2 / 2 := PolyRaw.snd.natDiv (PolyRaw.const 2)
  have hjobs := PolyRaw.listMap (f := fun φ i =>
    (d φ (i / 2) (i % 2), weight (anchors φ) (i / 2))) hr'
    ((lagP PolyRaw.fst ht (modP PolyRaw.snd (PolyRaw.const 2))).pair (weightP PolyRaw.fst ht))
  let cost (φ : CNF) (i k : ℕ) := weight (anchors φ) i * (i + 2 + d φ i k)
  have hc (k : ℕ) : PolyRaw fun x : CNF × ℕ => cost x.1 x.2 k :=
    (weightP PolyRaw.fst PolyRaw.snd).natMul ((PolyRaw.snd.natAdd (PolyRaw.const 2)).natAdd
      (lagP PolyRaw.fst PolyRaw.snd (PolyRaw.const k)))
  have hcost := (PolyRaw.listMap (f := fun φ i => cost φ i 0 + cost φ i 1) hr
    ((hc 0).natAdd (hc 1))).comp polySum
  refine (hjobs.pair hcost).congr fun φ => Prod.ext ?_ ?_
  · apply List.ext_getElem (by simp [shop, pack, n])
    intro i hi _
    simp [shop, pack, d]
  · change ((List.range (n φ)).map fun i => cost φ i 0 + cost φ i 1).sum =
      ∑ j : Jobs (n φ), cost φ j.1 j.2
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range]
    simp [Fin.sum_univ_two]

private theorem polyTransform : PolyRaw transform :=
  PolyRaw.ite polyValid (PolyRaw.snd.comp polyShop) (PolyRaw.const noShop)

/-- **SAT reduces to OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i|∑ w_i C_i`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker, Cheng, Knust and Shakhlevich (2004); Brucker and
Knust, scheduling classification, class `o_tra`. -/
public theorem satDec_polyManyOneRed_unitOpenShopDelaysWeighted :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitOpenShopDelaysWeightedDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim noShop transform),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (polyDecodable_prod polyDecodable_nat (polyDecodable_list
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_bool))))
        polyTransform noShop).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
      fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  cases he : bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [monotoneThreeSatDec, unitOpenShopDelaysWeightedDec, he, bitDecode_bitEncode,
      noShop_infeasible]
  | some i =>
    by_cases hv : valid i = true
    · have hw := (valid_iff i).mp hv
      simp only [monotoneThreeSatDec, unitOpenShopDelaysWeightedDec, he, Option.elim_some,
        transform, hv, ↓reduceIte, bitDecode_bitEncode, decide_eq_true_eq]
      simp [hw, UnitFlowShopDelaysWeighted.WellFormed, feasible_iff hw]
    · have hw := mt (valid_iff i).mpr hv
      simp [monotoneThreeSatDec, unitOpenShopDelaysWeightedDec, he, bitDecode_bitEncode,
        transform, hv, hw, noShop_infeasible]

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopDelaysWeighted

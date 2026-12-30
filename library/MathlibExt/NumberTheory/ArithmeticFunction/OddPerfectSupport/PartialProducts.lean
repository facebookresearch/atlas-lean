/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.SearchModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Partial products of abundances

An open exponent gives a finite sum below and the infinite sum above.
A fixed exponent gives equality at both ends. Folding those contributions
over the terms produces a completion in the sense of `Completion`.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

/-- Incorporate one known base, using both exact values for a fixed term. -/
def incorporate (s : Bool) (w : Bounds) (t : Term) : Bounds :=
  if t.fixed then
    let x := geom t.p t.k
    let y := t.p ^ t.k
    ⟨w.v * x, w.d * y, w.u * x, w.b * y⟩
  else w.openAt t.p (raise s t.p t.k)

/-- The two bounds before any visible prime has been accounted for. -/
def initial (o : Bool) : Bounds :=
  if o then ⟨1, 2, cutoff, 2 * (cutoff - 1)⟩ else ⟨1, 2, 1, 2⟩

/-- Fold the bounds, using one common restriction on odd exponents. -/
def estimates (o s : Bool) (ts : List Term) : Bounds :=
  ts.foldr (fun t w => incorporate s w t) (initial o)

/-- Bounds with the flag computed from the list. -/
def interval (o : Bool) (ts : List Term) := estimates o (locked o ts) ts

private def encloses (w : Bounds) (x : ℚ) : Prop :=
  0 < w.d ∧ (w.v : ℚ) * x ≤ w.d ∧ (w.b : ℚ) ≤ (w.u : ℚ) * x

variable {N E lo : ℕ} {o s : Bool} {ts : List Term} {t : Term} {w : Bounds} {x : ℚ}

private theorem enclose_initial (h : Candidate N E) (hg : o = true → cutoff ≤ E) :
    encloses (initial o) (∏ p ∈ visible N E o, abundance N p) := by
  cases o
  · simp [encloses, initial, visible, prod_abundance h.perfect]
  let X := ∏ p ∈ N.primeFactors.erase E, abundance N p
  have hx : 0 ≤ X := Finset.prod_nonneg fun p hp =>
    zero_le_one.trans (one_le_abundance N
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le)
  have he : X * abundance N E = 2 :=
    (Finset.prod_erase_mul _ _ h.mem).trans (prod_abundance h.perfect)
  have hl := mul_le_mul_of_nonneg_left
    (one_le_abundance N (Nat.prime_of_mem_primeFactors h.mem).two_le) hx
  have hu := ratio_bound N (by decide : 2 ≤ cutoff) (hg rfl)
  have hb := (le_div_iff₀
    (by exact_mod_cast (show 0 < cutoff - 1 by decide) : (0 : ℚ) < ↑(cutoff - 1 : ℕ))).mp hu
  change 0 < (2 : ℕ) ∧ (↑(1 : ℕ) : ℚ) * X ≤ ↑(2 : ℕ) ∧
    (↑(2 * (cutoff - 1) : ℕ) : ℚ) ≤ ↑cutoff * X
  rw [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  refine ⟨by decide, by linarith, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hb hx,
    congrArg (fun a : ℚ => a * (↑(cutoff - 1 : ℕ) : ℚ)) he]

private theorem enclose_step (hv : Term.Valid N E o t)
    (hs : t.fixed = false → raise s t.p t.k ≤ N.factorization t.p)
    (hx : 0 ≤ x) (hw : encloses w (x * abundance N t.p)) :
    encloses (incorporate s w t) x := by
  obtain ⟨hd, hl, hu⟩ := hw
  have hp := Nat.prime_of_mem_primeFactors (visible_sub _ _ _ hv.mem)
  have hp' := hp.pos
  unfold incorporate
  split
  · rename_i he
    have heq : abundance N t.p * (↑(t.p ^ t.k : ℕ) : ℚ) = geom t.p t.k := by
      rw [abundance, ← hv.eqn he, div_mul_cancel₀ _ (by positivity)]
    simp only [encloses, Nat.cast_mul, ← heq]
    refine ⟨Nat.mul_pos hd (pow_pos hp' _), ?_, ?_⟩
    · linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (t.p ^ t.k))]
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (t.p ^ t.k))]
  rename_i he
  let k := raise s t.p t.k
  have hk := abundance_lower hp.two_le (hs (Bool.eq_false_iff.mpr he))
  simp only [encloses, Bounds.openAt, Nat.cast_mul]
  refine ⟨Nat.mul_pos hd (pow_pos hp' _), ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (t.p ^ k)),
      mul_le_mul_of_nonneg_left hk (mul_nonneg (Nat.cast_nonneg w.v) hx)]
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (t.p - 1)),
    mul_le_mul_of_nonneg_left (abundance_upper N hp.two_le) (mul_nonneg (Nat.cast_nonneg w.u) hx)]

private theorem enclose_list (h : Candidate N E) (hg : o = true → cutoff ≤ E)
    (hn : (bases ts).Nodup) (hv : ∀ t ∈ ts, Term.Valid N E o t)
    (hs : ∀ t ∈ ts, t.fixed = false → raise s t.p t.k ≤ N.factorization t.p)
    (hx : 0 ≤ x)
    (he : x * (∏ p ∈ (bases ts).toFinset, abundance N p) =
      ∏ p ∈ visible N E o, abundance N p) : encloses (estimates o s ts) x := by
  induction ts generalizing x with
  | nil =>
    simp only [bases, List.map_nil, List.toFinset_nil, Finset.prod_empty, mul_one] at he
    subst x
    exact enclose_initial h hg
  | cons t ts ih =>
    have ht := hv t List.mem_cons_self
    change (t.p :: bases ts).Nodup at hn
    obtain ⟨hnot, hn⟩ := List.nodup_cons.mp hn
    apply enclose_step ht (hs t List.mem_cons_self) hx
    apply ih hn (fun u hu => hv u (List.mem_cons_of_mem _ hu))
      (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    · exact mul_nonneg hx (zero_le_one.trans
        (one_le_abundance N (Nat.prime_of_mem_primeFactors (visible_sub _ _ _ ht.mem)).two_le))
    change x * (∏ p ∈ (t.p :: bases ts).toFinset, abundance N p) = _ at he
    rwa [List.toFinset_cons, Finset.prod_insert (by simpa using hnot), ← mul_assoc] at he

/-- A candidate consistent with the listed terms completes the computed
interval with the abundances of its remaining visible prime divisors. -/
theorem Fits.completion (h : Fits N E o ts lo) :
    Completion o (locked o ts) (bases ts) (interval o ts) (rest N E o ts) (abundance N) := by
  have hx : 0 ≤ ∏ p ∈ rest N E o ts, abundance N p := by
    apply Finset.prod_nonneg
    intro p hp
    have hm := visible_sub N E o (Finset.mem_sdiff.mp hp).1
    exact zero_le_one.trans (one_le_abundance N (Nat.prime_of_mem_primeFactors hm).two_le)
  obtain ⟨hd, hl, hu⟩ := enclose_list h.cand h.large h.distinct h.valid
    (fun _ ht => h.raised ht) hx (Finset.prod_sdiff h.subset)
  refine ⟨?_, ?_, hd, hl, hu⟩
  · rw [h.cover]
    cases o
    · exact Or.inr (h.cand.supplies h.cand.small_factors.1)
    exact Or.inl rfl
  intro p hp
  exact h.cand.factor (visible_sub _ _ _ (Finset.mem_sdiff.mp hp).1)
    (h.lower.trans_le (h.unlisted _ hp)) (h.off_rest hp)

/-- Integer test for the lower bound not exceeding one and for the upper
bound to reach one even if all free places were filled at `lo`. -/
def viable (w : Bounds) (lo r : ℕ) : Bool :=
  w.v ≤ w.d && w.b * (lo - 1) ^ r ≤ w.u * lo ^ r

/-- A consistent state passes both abundance comparisons. -/
theorem Fits.viable (h : Fits N E o ts lo) :
    OddPerfectSupport.viable (interval o ts) lo (capacity o - ts.length) = true := by
  let w := interval o ts
  let r := capacity o - ts.length
  let R := rest N E o ts
  have hlo : 2 ≤ lo := by have := h.lower; omega
  have hi := h.completion
  have h1 : 1 ≤ ∏ p ∈ R, abundance N p :=
    Finset.one_le_prod₀ fun p hp => (hi.valid p hp).one
  have hlow : (w.v : ℚ) ≤ w.d :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h1).trans hi.lower
  have hr : ∏ p ∈ R, abundance N p ≤ ceilingRatio lo ^ r := by
    calc
      _ ≤ ∏ _p ∈ R, ceilingRatio lo := Finset.prod_le_prod₀
        (fun p hp => zero_le_one.trans (hi.valid p hp).one)
        (fun p hp => ratio_bound N hlo (h.unlisted p hp))
      _ ≤ _ := by
        rw [Finset.prod_const]
        exact pow_le_pow_right₀ ((one_le_div
          (by exact_mod_cast (show 0 < lo - 1 by omega))).mpr
            (by exact_mod_cast Nat.sub_le lo 1)) h.slots
  have hu : (w.b : ℚ) ≤ w.u * ceilingRatio lo ^ r :=
    hi.upper.trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
  have hpos : (0 : ℚ) < ↑(lo - 1 : ℕ) := by exact_mod_cast (show 0 < lo - 1 by omega)
  rw [ceilingRatio, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hpos _)] at hu
  simp only [OddPerfectSupport.viable, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by exact_mod_cast hlow, by exact_mod_cast hu⟩

end MetaMathlibExt.OddPerfectSupport

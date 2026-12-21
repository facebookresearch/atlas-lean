/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith

/-!
# Supporting faces and roots of a valued polynomial

## References

* Kiran S. Kedlaya, [*Newton polygons*](https://kskedlaya.org/18.787/newton-poly.pdf), MIT 18.787, Fall 2007, §§1–2, Corollaries 2–3, pp. 1–2.
-/

namespace Polynomial

-- The maximizing coefficients need not form an interval. Only its two endpoints are asserted.
private structure Ends (w : ℕ → ℝ) (l h : ℕ) (M : ℝ) : Prop where
  pos : 0 < M
  bound : ∀ i, w i ≤ M
  left : w l = M
  right : w h = M
  before : ∀ i < l, w i < M
  after_ : ∀ i, h < i → w i < M

private lemma Ends.scale {w : ℕ → ℝ} {l h : ℕ} {M c : ℝ} (e : Ends w l h M) (hc : 0 < c) :
    Ends (fun i ↦ c * w i) l h (c * M) :=
  ⟨mul_pos hc e.pos, fun i ↦ mul_le_mul_of_nonneg_left (e.bound i) hc.le,
    congrArg (c * ·) e.left, congrArg (c * ·) e.right,
    fun i hi ↦ mul_lt_mul_of_pos_left (e.before i hi) hc,
    fun i hi ↦ mul_lt_mul_of_pos_left (e.after_ i hi) hc⟩

private def shift (w : ℕ → ℝ) : ℕ → ℝ | 0 => 0 | i + 1 => w i

private lemma Ends.shift {w : ℕ → ℝ} {l h : ℕ} {M : ℝ} (e : Ends w l h M) :
    Ends (shift w) (l + 1) (h + 1) M := by
  refine ⟨e.pos, ?_, e.left, e.right, ?_, ?_⟩
  · intro i; cases i with | zero => exact e.pos.le | succ i => exact e.bound i
  · intro i hi; cases i with | zero => exact e.pos | succ i => exact e.before i (by omega)
  · intro i hi; cases i with | zero => omega | succ i => exact e.after_ i (by omega)

private structure UltraMax (w u v : ℕ → ℝ) : Prop where
  le : ∀ i, w i ≤ max (u i) (v i)
  eq_of_ne : ∀ i, u i ≠ v i → w i = max (u i) (v i)

private lemma UltraMax.swap {w u v : ℕ → ℝ} (q : UltraMax w u v) : UltraMax w v u :=
  ⟨fun i ↦ (q.le i).trans_eq (max_comm ..), fun i h ↦ (q.eq_of_ne i h.symm).trans (max_comm ..)⟩

private lemma dominant {w u v : ℕ → ℝ} {l h : ℕ} {M : ℝ} (q : UltraMax w u v)
    (e : Ends u l h M) (hv : ∀ i, v i < M) : Ends w l h M := by
  have he (i : ℕ) (hi : u i = M) : w i = M := by
    rw [q.eq_of_ne i (hi ▸ (hv i).ne'), hi, max_eq_left (hv i).le]
  exact ⟨e.pos, fun i ↦ (q.le i).trans (max_le (e.bound i) (hv i).le), he l e.left,
    he h e.right, fun i hi ↦ (q.le i).trans_lt (max_lt (e.before i hi) (hv i)),
    fun i hi ↦ (q.le i).trans_lt (max_lt (e.after_ i hi) (hv i))⟩

private lemma tied {w u v : ℕ → ℝ} {l h : ℕ} {M : ℝ} (q : UltraMax w u v)
    (e : Ends u (l + 1) (h + 1) M) (f : Ends v l h M) : Ends w l (h + 1) M := by
  refine ⟨e.pos, fun i ↦ (q.le i).trans (max_le (e.bound i) (f.bound i)), ?_, ?_,
    fun i hi ↦ (q.le i).trans_lt (max_lt (e.before i (by omega)) (f.before i hi)),
    fun i hi ↦ (q.le i).trans_lt (max_lt (e.after_ i hi) (f.after_ i (by omega)))⟩
  · have ha := e.before l (Nat.lt_succ_self _)
    rw [q.eq_of_ne l (f.left ▸ ha.ne), f.left, max_eq_right ha.le]
  · have ha := f.after_ (h + 1) (Nat.lt_succ_self _)
    rw [q.eq_of_ne (h + 1) (e.right ▸ ha.ne'), e.right, max_eq_left ha.le]

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private abbrev weight (f : K[X]) (r : ℝ) (i : ℕ) := ‖f.coeff i‖ * r ^ i

private lemma linear_bounds (f : K[X]) (a : K) {r : ℝ} (hr : 0 < r) :
    UltraMax (weight (f * (X - C a)) r) (fun i ↦ r * shift (weight f r) i)
      (fun i ↦ ‖a‖ * weight f r i) := by
  have hu (i : ℕ) : ‖(f * X).coeff i‖ * r ^ i = r * shift (weight f r) i := by
    cases i with
    | zero => simp [shift]
    | succ i => rw [coeff_mul_X, pow_succ]; dsimp [shift]; ring
  have hv (i : ℕ) : ‖(- (f * C a).coeff i)‖ * r ^ i = ‖a‖ * weight f r i := by
    rw [norm_neg, coeff_mul_C, norm_mul]; ring
  have he (i : ℕ) : (f * (X - C a)).coeff i = (f * X).coeff i + -(f * C a).coeff i := by
    rw [mul_sub, coeff_sub, sub_eq_add_neg]
  constructor
  · intro i
    change ‖_‖ * _ ≤ _
    rw [he, ← hu, ← hv, ← max_mul_of_nonneg _ _ (pow_pos hr i).le]
    exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max ..) (pow_pos hr i).le
  · intro i hne
    rw [← hu, ← hv] at hne ⊢
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (fun eq ↦ hne (congrArg (· * r ^ i) eq))
    change ‖_‖ * _ = _
    rw [he, h, max_mul_of_nonneg _ _ (pow_pos hr i).le]

private lemma add_root {f : K[X]} {r M : ℝ} {l h : ℕ} (hr : 0 < r) (e : Ends (weight f r) l h M)
    (a : K) : ∃ N, Ends (weight (f * (X - C a)) r)
      (if ‖a‖ < r then l + 1 else l) (if ‖a‖ ≤ r then h + 1 else h) N := by
  have q := linear_bounds f a hr
  rcases lt_trichotomy ‖a‖ r with ha | ha | ha
  · rw [ite_eq_left ha, ite_eq_left ha.le]
    refine ⟨_, dominant q (e.shift.scale hr) fun i ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_left (e.bound i) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right ha e.pos)
  · rw [ha, ite_eq_right (lt_irrefl _), ite_eq_left le_rfl]
    rw [ha] at q
    exact ⟨_, tied q (e.shift.scale hr) (e.scale hr)⟩
  · rw [ite_eq_right ha.not_gt, ite_eq_right ha.not_ge]
    refine ⟨_, dominant q.swap (e.scale (hr.trans ha)) fun i ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_left (e.shift.bound i) hr.le).trans_lt
      (mul_lt_mul_of_pos_right ha e.pos)

private lemma product_ends (c : K) (hc : c ≠ 0) (s : Multiset K) {r : ℝ} (hr : 0 < r) :
    ∃ M, Ends (weight (C c * (s.map fun a ↦ X - C a).prod) r)
      (s.countP fun a ↦ ‖a‖ < r) (s.countP fun a ↦ ‖a‖ ≤ r) M := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Multiset.countP_zero]
    refine ⟨‖c‖, norm_pos_iff.mpr hc, ?_, by simp [weight], by simp [weight], by omega, ?_⟩
    · intro i; cases i <;> simp [weight, norm_nonneg]
    · intro i hi; have h : i ≠ 0 := by omega
      simp [weight, coeff_C_of_ne_zero h, hc]
  | cons a s ih =>
    obtain ⟨M, he⟩ := ih
    obtain ⟨N, hN⟩ := add_root hr he a
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.countP_cons]
    rw [mul_comm (X - C a), ← mul_assoc]
    refine ⟨N, ?_⟩
    split_ifs at * <;> simpa using hN

/-- **Root valuations from Newton polygon faces.** For a nonzero split polynomial $f$ over a
nonarchimedean normed field and a radius $r>0$, the *least* index maximizing $|a_i|r^i$ is the
number of roots with $|z|<r$ and the *greatest* such index counts $|z|\le r$, with multiplicity.
Their difference, the face width, counts roots of norm exactly $r$. For the convention with
horizontal coordinate $-i$ and valuation $v=-\log|\cdot|$, this is the face of slope $-\log r$.

Source: Kiran S. Kedlaya, [*Newton polygons*](https://kskedlaya.org/18.787/newton-poly.pdf),
MIT 18.787, Fall 2007, §§1–2, Corollaries 2–3, pp. 1–2,
for ordinary polynomials; the exact endpoint counts at a radius are derived here. -/
public theorem newtonPolygon_root_counts (f : K[X]) (hf : f ≠ 0) (hs : f.Splits) {r : ℝ}
    (hr : 0 < r) :
    let S := {i : ℕ | ∀ j : ℕ, ‖f.coeff j‖ * r ^ j ≤ ‖f.coeff i‖ * r ^ i}
    IsLeast S (f.roots.countP fun z ↦ ‖z‖ < r) ∧ IsGreatest S (f.roots.countP fun z ↦ ‖z‖ ≤ r) ∧
      (f.roots.countP fun z ↦ ‖z‖ ≤ r) - (f.roots.countP fun z ↦ ‖z‖ < r) =
        f.roots.countP fun z ↦ ‖z‖ = r := by
  classical
  obtain ⟨M, he⟩ := product_ends f.leadingCoeff (leadingCoeff_ne_zero.mpr hf) f.roots hr
  rw [C_leadingCoeff_mul_prod_multiset_X_sub_C (splits_iff_card_roots.mp hs)] at he
  dsimp only
  refine ⟨⟨fun i ↦ (he.bound i).trans_eq he.left.symm, fun i hi ↦ ?_⟩,
    ⟨fun i ↦ (he.bound i).trans_eq he.right.symm, fun i hi ↦ ?_⟩, ?_⟩
  · exact le_of_not_gt fun h ↦ (he.before _ h).not_ge (he.left ▸ hi _)
  · exact le_of_not_gt fun h ↦ (he.after_ _ h).not_ge (he.right ▸ hi _)
  · suffices H : ∀ s : Multiset K, (s.countP fun z ↦ ‖z‖ ≤ r) =
        (s.countP fun z ↦ ‖z‖ < r) + (s.countP fun z ↦ ‖z‖ = r) by rw [H]; omega
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.countP_cons, ih]
      rcases lt_trichotomy ‖a‖ r with h | h | h
      · simp [h, h.le, h.ne]; omega
      · simp [h]; omega
      · simp [h.not_gt, h.not_ge, h.ne']

end Polynomial

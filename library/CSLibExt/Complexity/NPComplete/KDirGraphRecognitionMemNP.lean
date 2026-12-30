/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KDirGraphRecognitionDefs
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Polynomial certificates for recognition of segment graphs with boundedly many slopes

Only vertices appearing in an edge need a record. We slightly extend the segments to turn
endpoint contacts into strict overlaps or crossings. At fixed slopes, these conditions are
linear in the abscissas and intercepts. Using the same variable for equal intercepts preserves
collinearity. A maximal set of tight constraints gives polynomial expressions in the slopes
for a feasible vector up to scaling.

To find short rational slopes, maximize the product of the strict tests on their closed
region in the unit cube. Perturbing this objective yields a determinant equation for its
limiting value. The matrix has polynomial order because the number of slopes is fixed.
A lower bound on the maximum then controls how far the slopes can be rounded. The verifier
needs only the resulting integer drawing, not the inequalities or the determinant.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KDirGraphRecognition

noncomputable section
open Finset Filter Topology

/-! ## Size bounds for integer polynomials

Use an expansion with repetitions: the sum of absolute coefficients before collecting terms
also bounds every specialization to the unit cube. In particular we can bound a determinant
without reasoning about cancellation in its coefficients.
-/

variable {σ : Type} [Fintype σ]

private def mon (e : σ → ℕ) (x : σ → ℝ) := ∏ i, x i ^ e i

private def Expansion (f : (σ → ℝ) → ℝ) (d H : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : I → σ → ℕ) (a : I → ℤ),
    (∀ i, ∑ j, e i j ≤ d) ∧ (∑ i, (a i).natAbs) ≤ H ∧
    ∀ x, f x = ∑ i, (a i : ℝ) * mon (e i) x

namespace Expansion

variable {f g : (σ → ℝ) → ℝ} {d h D H : ℕ}

private theorem mono (hf : Expansion f d h) (hd : d ≤ D) (hh : h ≤ H) : Expansion f D H := by
  obtain ⟨I, fi, e, a, he, ha, hv⟩ := hf
  exact ⟨I, fi, e, a, fun i => (he i).trans hd, ha.trans hh, hv⟩

private theorem const (a : ℤ) : Expansion (fun _ : σ → ℝ => (a : ℝ)) 0 a.natAbs := by
  refine ⟨Unit, inferInstance, fun _ _ => 0, fun _ => a, ?_, ?_, ?_⟩ <;> simp [mon]

private theorem one : Expansion (fun _ : σ → ℝ => 1) 0 1 := by
  simpa using const (σ := σ) 1

private theorem zero : Expansion (fun _ : σ → ℝ => 0) d h := by
  simpa using (const (σ := σ) 0).mono (Nat.zero_le d) (by simp : Int.natAbs 0 ≤ h)

private theorem coord (i : σ) : Expansion (fun x : σ → ℝ => x i) 1 1 := by
  classical
  refine ⟨Unit, inferInstance, fun _ j => if j = i then 1 else 0, fun _ => 1, ?_, ?_, ?_⟩ <;>
    simp [mon]

private theorem neg (hf : Expansion f d h) : Expansion (fun x => -f x) d h := by
  obtain ⟨I, fi, e, a, he, ha, hv⟩ := hf
  refine ⟨I, fi, e, -a, he, by simpa, fun x => ?_⟩
  simp [hv, sum_neg_distrib]

private theorem add (hf : Expansion f d h) (hg : Expansion g d H) :
    Expansion (fun x => f x + g x) d (h + H) := by
  obtain ⟨I, fi, e, a, he, ha, hv⟩ := hf
  obtain ⟨J, fj, r, b, hr, hb, hw⟩ := hg
  refine ⟨I ⊕ J, inferInstance, Sum.elim e r, Sum.elim a b, ?_, ?_, fun x => ?_⟩
  · exact Sum.rec he hr
  · simpa [Fintype.sum_sum_type] using Nat.add_le_add ha hb
  · simp [hv, hw, Fintype.sum_sum_type]

private theorem sub (hf : Expansion f d h) (hg : Expansion g d H) :
    Expansion (fun x => f x - g x) d (h + H) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem mul (hf : Expansion f d h) (hg : Expansion g D H) :
    Expansion (fun x => f x * g x) (d + D) (h * H) := by
  obtain ⟨I, fi, e, a, he, ha, hv⟩ := hf
  obtain ⟨J, fj, r, b, hr, hb, hw⟩ := hg
  refine ⟨I × J, inferInstance, fun ij => e ij.1 + r ij.2, fun ij => a ij.1 * b ij.2,
    fun ij => ?_, ?_, fun x => ?_⟩
  · simpa [sum_add_distrib] using Nat.add_le_add (he ij.1) (hr ij.2)
  · simpa [Fintype.sum_prod_type, Int.natAbs_mul, sum_mul_sum] using Nat.mul_le_mul ha hb
  · simp only [hv, hw, sum_mul_sum, Fintype.sum_prod_type]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    simp only [mon, Pi.add_apply, pow_add, prod_mul_distrib, Int.cast_mul]
    ring

variable {ι : Type} {p : ι → (σ → ℝ) → ℝ}

private theorem sum (s : Finset ι) (hp : ∀ i ∈ s, Expansion (p i) d h) :
    Expansion (fun x => ∑ i ∈ s, p i x) d (s.card * h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (σ := σ) (d := d) (h := 0))
  | @insert a s hn ih =>
    simpa [hn, add_mul, add_comm] using
      (hp a (mem_insert_self ..)).add (ih fun i hi => hp i (mem_insert_of_mem hi))

private theorem prod (s : Finset ι) (hp : ∀ i ∈ s, Expansion (p i) d h) :
    Expansion (fun x => ∏ i ∈ s, p i x) (s.card * d) (h ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (σ := σ))
  | @insert a s hn ih =>
    simpa [hn, add_mul, add_comm, pow_succ'] using
      (hp a (mem_insert_self ..)).mul (ih fun i hi => hp i (mem_insert_of_mem hi))

private theorem det [Fintype ι] [DecidableEq ι] (M : (σ → ℝ) → Matrix ι ι ℝ)
    (hM : ∀ i j, Expansion (fun x => M x i j) d h) :
    Expansion (fun x => (M x).det) (Fintype.card ι * d)
      ((Fintype.card ι).factorial * h ^ Fintype.card ι) := by
  rw [← Fintype.card_perm (α := ι)]
  simp only [Matrix.det_apply, ← card_univ]
  apply sum (p := fun π x => Equiv.Perm.sign π • ∏ j, M x (π j) j)
  intro π _
  have hp := prod (p := fun j x => M x (π j) j) univ (fun j _ => hM (π j) j)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e
  · simpa [e] using hp
  · simpa [e, Units.smul_def] using hp.neg

private theorem continuous (hf : Expansion f d h) : Continuous f := by
  obtain ⟨I, fi, e, a, -, -, hv⟩ := hf
  rw [funext hv]
  unfold mon
  fun_prop

private theorem real_bound {I : Type} [Fintype I] {a : I → ℤ} (ha : ∑ i, (a i).natAbs ≤ h) :
    ∑ i, |(a i : ℝ)| ≤ (h : ℝ) := by
  have h' : ∑ i, |a i| ≤ (h : ℤ) := by
    simpa [Int.natCast_natAbs] using (Int.ofNat_le.mpr ha)
  exact_mod_cast h'

private theorem bound (hf : Expansion f d h) {x : σ → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    |f x| ≤ (h : ℝ) := by
  obtain ⟨I, fi, e, a, -, ha, hv⟩ := hf
  rw [hv]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => ?_).trans (real_bound ha))
  rw [abs_mul, mon, abs_prod]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro j _
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (hx j)

end Expansion

/-! ## Critical values

The perturbation parameter and the objective value are the two variables of a determinant.
Collect like powers before extracting the lowest power of the parameter: at zero the
unmodified determinant can vanish identically, even when the critical value is isolated.
-/

private def tz (t z : ℝ) (b : Bool) := if b then t else z

private theorem collect {f : (Bool → ℝ) → ℝ} {d h : ℕ} (hf : Expansion f d h)
    (hne : ∃ x, f x ≠ 0) :
    ∃ (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℤ), S.Nonempty ∧ (∀ p ∈ S, a p ≠ 0) ∧
      ∑ p ∈ S, |(a p : ℝ)| ≤ (h : ℝ) ∧
      ∀ t z, f (tz t z) = ∑ p ∈ S, (a p : ℝ) * t ^ p.1 * z ^ p.2 := by
  classical
  obtain ⟨I, fi, e, c, -, hc, hv⟩ := hf
  let r (i : I) := (e i true, e i false)
  let T := univ.image r
  let a (p : ℕ × ℕ) := ∑ i with r i = p, c i
  let S := T.filter fun p => a p ≠ 0
  have hr : ∀ i ∈ univ, r i ∈ T := fun i hi => mem_image_of_mem r hi
  have eq (x : Bool → ℝ) : f x = ∑ p ∈ S, (a p : ℝ) * x true ^ p.1 * x false ^ p.2 := by
    rw [hv, ← sum_fiberwise_of_maps_to hr]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    rw [show (if a p ≠ 0 then (a p : ℝ) * x true ^ p.1 * x false ^ p.2 else 0) =
      (a p : ℝ) * x true ^ p.1 * x false ^ p.2 by by_cases h : a p = 0 <;> simp [h]]
    simp only [a, Int.cast_sum, sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [← (mem_filter.mp hi).2]
    simp [r, mon, mul_assoc]
  refine ⟨S, a, ?_, fun p hp => (mem_filter.mp hp).2, ?_, fun t z => eq (tz t z)⟩
  · obtain ⟨x, hx⟩ := hne
    by_contra! he
    exact hx (by simp [eq, he])
  · have hb := Expansion.real_bound hc
    rw [← sum_fiberwise_of_maps_to hr] at hb
    apply le_trans _ hb
    apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _))
    apply sum_le_sum
    intro p _
    simp only [a, Int.cast_sum]
    exact abs_sum_le_sum_abs ..

private theorem limit_bound {f : (Bool → ℝ) → ℝ} {d h : ℕ} (hf : Expansion f d h)
    (hne : ∃ x, f x ≠ 0) {t y : ℕ → ℝ} {z : ℝ} (hz : 0 < z)
    (ht : Tendsto t atTop (𝓝 0)) (htp : ∀ n, 0 < t n) (hy : Tendsto y atTop (𝓝 z))
    (he : ∀ᶠ n in atTop, f (tz (t n) (y n)) = 0) : 1 ≤ z * (h + 1 : ℝ) := by
  obtain ⟨S, a, hS, ha, hb, eq⟩ := collect hf hne
  obtain ⟨m, hm, hmin⟩ := S.exists_min_image Prod.fst hS
  let T := S.filter fun p => p.1 = m.1
  let g (u v : ℝ) := ∑ p ∈ S, (a p : ℝ) * u ^ (p.1 - m.1) * v ^ p.2
  have hg : Tendsto (fun n => g (t n) (y n)) atTop (𝓝 (g 0 z)) := by
    exact tendsto_finsetSum S fun p _ =>
      (tendsto_const_nhds.mul (ht.pow (p.1 - m.1))).mul (hy.pow p.2)
  have heq : (fun n => g (t n) (y n)) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [he] with n hn
    apply mul_left_cancel₀ (pow_ne_zero m.1 (htp n).ne')
    rw [mul_zero, ← hn, eq]
    unfold g
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [← mul_assoc, mul_left_comm, ← pow_add, Nat.add_sub_of_le (hmin p hp)]
  have root : ∑ p ∈ T, (a p : ℝ) * z ^ p.2 = 0 := by
    apply Eq.trans _ (tendsto_nhds_unique hg heq.tendsto)
    unfold T g
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    rcases (hmin p hp).eq_or_lt with h | h
    · simp [h]
    · simp [ne_of_gt h, zero_pow (Nat.sub_pos_of_lt h).ne']
  by_cases hz1 : 1 < z
  · nlinarith [show 0 ≤ (h : ℝ) by positivity]
  obtain ⟨q, hq, hqmin⟩ := T.exists_min_image Prod.snd ⟨m, mem_filter.mpr ⟨hm, rfl⟩⟩
  have er : (∑ p ∈ T, (a p : ℝ) * z ^ (p.2 - q.2)) = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero q.2 hz.ne')
    rw [zero_mul, ← root, sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (hqmin p hp)]
  rw [← add_sum_erase _ _ hq, Nat.sub_self, pow_zero, mul_one] at er
  have hq1 : 1 ≤ |(a q : ℝ)| := by exact_mod_cast Int.one_le_abs (ha q (mem_filter.mp hq).1)
  rw [eq_neg_of_add_eq_zero_left er, abs_neg] at hq1
  have htS : T.erase q ⊆ S := (erase_subset q T).trans (filter_subset _ _)
  have hle : ∑ p ∈ T.erase q, |(a p : ℝ)| ≤ (h : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg htS (fun _ _ _ => abs_nonneg _)).trans hb
  calc
    _ ≤ _ := hq1
    _ ≤ _ := abs_sum_le_sum_abs ..
    _ ≤ ∑ p ∈ T.erase q, |(a p : ℝ)| * z := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hne, hmem⟩ := mem_erase.mp hp
      have hlt : q.2 < p.2 := (hqmin p hmem).lt_of_ne fun h => hne (Prod.ext
        ((mem_filter.mp hmem).2.trans (mem_filter.mp hq).2.symm) h.symm)
      rw [abs_mul, abs_pow, abs_of_pos hz]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hz.le (le_of_not_gt hz1)
        (Nat.sub_pos_of_lt hlt).ne') (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; nlinarith

private theorem term_le {e : σ → ℕ} {d : ℕ} (he : ∑ j, e j ≤ d) (i : σ) : e i ≤ d :=
  (single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans he

private theorem partial_expansion [DecidableEq σ] {f : (σ → ℝ) → ℝ} {d H : ℕ}
    (hf : Expansion f d H) (i : σ) :
    ∃ g, Expansion g d (H * d) ∧
      ∀ x, HasDerivAt (fun u => f (Function.update x i u)) (g x) (x i) := by
  obtain ⟨I, fi, e, a, he, ha, hv⟩ := hf
  let r (j : I) := Function.update (e j) i (e j i - 1)
  let b (j : I) := a j * (e j i : ℤ)
  refine ⟨fun x => ∑ j, (b j : ℝ) * mon (r j) x, ⟨I, fi, r, b, ?_, ?_, fun _ => rfl⟩, ?_⟩
  · intro j
    apply le_trans _ (he j)
    apply sum_le_sum
    intro k _
    by_cases hk : k = i <;> simp [r, hk]
  · apply le_trans _ (Nat.mul_le_mul_right d ha)
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    simpa [b, Int.natAbs_mul] using Nat.mul_le_mul_left (a j).natAbs (term_le (he j) i)
  · intro x
    simp only [hv]
    apply HasDerivAt.fun_sum
    intro j _
    let t := ∏ k ∈ univ.erase i, x k ^ e j k
    have ht (u : ℝ) : mon (e j) (Function.update x i u) = t * u ^ e j i := by
      unfold mon
      rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self]
      congr 1
      exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
    have hr : mon (r j) x = t * x i ^ (e j i - 1) := by
      unfold mon r
      rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self]
      congr 1
      exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
    simp only [ht, hr, b, Int.cast_mul, Int.cast_natCast]
    convert ((hasDerivAt_pow (e j i) (x i)).const_mul t).const_mul (a j : ℝ) using 1
    ring

private abbrev BasisIndex (σ : Type) [Fintype σ] (L : ℕ) :=
  {e : σ → ℕ // ∑ i, e i ≤ L}

private def box {L : ℕ} (e : BasisIndex σ L) (i : σ) : Fin (L + 1) :=
  ⟨e.val i, Nat.lt_succ_of_le (term_le e.property i)⟩

private theorem box_inj {L : ℕ} : Function.Injective (box (σ := σ) (L := L)) := by
  intro a b h
  exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

private theorem row_of_expansion {d h L : ℕ} [Fintype (BasisIndex σ L)]
    {f : (σ → ℝ) → ℝ} (hf : Expansion f d h) (u : σ → ℕ) (hu : (∑ i, u i) + d ≤ L) :
    ∃ c : BasisIndex σ L → ℤ, (∀ j, (c j).natAbs ≤ h) ∧
      ∀ x, ∑ j, (c j : ℝ) * mon j.val x = f x * mon u x := by
  classical
  obtain ⟨I, fi, e, a, he, ha, hv⟩ := hf
  let r (i : I) : BasisIndex σ L := ⟨u + e i, by
    simp only [Pi.add_apply, sum_add_distrib]
    exact (Nat.add_le_add_left (he i) _).trans hu⟩
  refine ⟨fun j => ∑ i with r i = j, a i, fun j => ?_, fun x => ?_⟩
  · have h' := (abs_sum_le_sum_abs a (univ.filter fun i => r i = j)).trans
      (sum_le_univ_sum_of_nonneg (fun i => abs_nonneg (a i)))
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
    exact h'.trans (by simpa [Int.natCast_natAbs] using (Int.ofNat_le.mpr ha))
  · rw [hv, sum_mul, ← sum_fiberwise_of_maps_to (g := r) (t := univ)
        (s := (univ : Finset I)) (fun i _ => mem_univ (r i))]
    apply sum_congr rfl
    intro j _
    simp only [Int.cast_sum, sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [← (mem_filter.mp hi).2]
    simp only [mon, r, Pi.add_apply, pow_add, prod_mul_distrib]
    ring

-- Rows of low degree encode the value equation. Every other row encodes a stationary
-- equation, multiplied by a monomial. The row's own monomial always has coefficient
-- either the value or the perturbation parameter, in addition to the integer matrix.
private theorem value_rows {d H : ℕ} {P : (σ → ℝ) → ℝ}
    (hP : Expansion P d H) {g : σ → (σ → ℝ) → ℝ} (hg : ∀ i, Expansion (g i) d (H * d))
    (L : ℕ) (hL : L = Fintype.card σ * d + d) [Fintype (BasisIndex σ L)]
    (e : BasisIndex σ L) :
    ∃ (b : Bool) (c : BasisIndex σ L → ℤ), (∀ j, (c j).natAbs ≤ H * (d + 1)) ∧
      ∀ (x : σ → ℝ) (t : ℝ), (∀ i, g i x = t * x i ^ (d + 1)) →
        ∑ j, (c j : ℝ) * mon j.val x = tz t (P x) b * mon e.val x := by
  classical
  by_cases h : ∃ i, d + 1 ≤ e.val i
  · obtain ⟨i, hi⟩ := h
    let u := Function.update e.val i (e.val i - (d + 1))
    have hu : (∑ j, u j) + d ≤ L := by
      have h := e.property
      rw [← sum_erase_add _ _ (mem_univ i)] at h ⊢
      have he : ∑ j ∈ univ.erase i, u j = ∑ j ∈ univ.erase i, e.val j :=
        sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
      rw [he, show u i = e.val i - (d + 1) by simp [u]]
      omega
    obtain ⟨c, hc, he⟩ := row_of_expansion (hg i) u hu
    refine ⟨true, c, fun j => (hc j).trans (Nat.mul_le_mul_left H (Nat.le_succ d)), ?_⟩
    intro x t h
    rw [he, h i, mul_assoc]
    change t * _ = t * _
    congr 1
    unfold mon
    rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (fun j => x j ^ e.val j) (mem_univ i)]
    have hp : ∏ j ∈ univ.erase i, x j ^ u j = ∏ j ∈ univ.erase i, x j ^ e.val j :=
      prod_congr rfl fun j hj => by simp [u, (mem_erase.mp hj).1]
    rw [hp, mul_left_comm, ← pow_add, show d + 1 + u i = e.val i by simp [u, Nat.add_sub_of_le hi]]
  · push Not at h
    have hu : (∑ j, e.val j) + d ≤ L := by
      apply le_trans _ hL.ge
      apply Nat.add_le_add_right
      simpa using sum_le_card_nsmul univ e.val d (fun i _ => Nat.le_of_lt_succ (h i))
    obtain ⟨c, hc, he⟩ := row_of_expansion hP e.val hu
    exact ⟨false, c, fun j => (hc j).trans (Nat.le_mul_of_pos_right H (by omega)),
      fun x _ _ => he x⟩

private def dimBound (k d : ℕ) := (k * d + d + 1) ^ k

private def criticalBits (k d h : ℕ) := dimBound k d * (dimBound k d + h + (d + 1) + 1) + 1

private theorem pow_bound (n : ℕ) : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le

private theorem det_bound {n N a b : ℕ} (hn : n ≤ N) (ha : a ≤ 2 ^ b) :
    n.factorial * a ^ n ≤ 2 ^ (N * (N + b)) := by
  calc
    _ ≤ n ^ n * (2 ^ b) ^ n := Nat.mul_le_mul (Nat.factorial_le_pow n) (Nat.pow_le_pow_left ha n)
    _ ≤ (2 ^ N) ^ n * (2 ^ b) ^ n := by gcongr; exact hn.trans (pow_bound N)
    _ = 2 ^ (n * (N + b)) := by rw [← mul_pow, ← pow_add, ← pow_mul, mul_comm n]
    _ ≤ _ := by gcongr

private theorem critical_bound {d h : ℕ} {P : (σ → ℝ) → ℝ}
    (hP : Expansion P d (2 ^ h)) {g : σ → (σ → ℝ) → ℝ}
    (hg : ∀ i, Expansion (g i) d (2 ^ h * d)) {t : ℕ → ℝ} {x : ℕ → σ → ℝ} {z : ℝ}
    (hz : 0 < z) (ht : Tendsto t atTop (𝓝 0)) (htp : ∀ n, 0 < t n)
    (hy : Tendsto (fun n => P (x n)) atTop (𝓝 z))
    (he : ∀ᶠ n in atTop, ∀ i, g i (x n) = t n * (x n i) ^ (d + 1)) :
    1 ≤ z * 2 ^ criticalBits (Fintype.card σ) d h := by
  classical
  let L := Fintype.card σ * d + d
  let E := BasisIndex σ L
  let _ : Fintype E := Fintype.ofInjective box box_inj
  let H := 2 ^ h * (d + 1)
  let N := dimBound (Fintype.card σ) d
  have hn : Fintype.card E ≤ N := by
    simpa [Fintype.card_fun, N, dimBound, L] using
      Fintype.card_le_of_injective (box (σ := σ) (L := L)) box_inj
  choose b c hc hrow using value_rows hP hg L rfl
  let M (y : Bool → ℝ) : Matrix E E ℝ :=
    Matrix.of fun i j => (c i j : ℝ) - if j = i then y (b i) else 0
  have hm : ∀ i j, Expansion (fun y => M y i j) 1 (H + 1) := by
    intro i j
    have h1 := (Expansion.const (σ := Bool) (c i j)).mono (Nat.zero_le 1) (hc i j)
    apply h1.sub
    by_cases hij : j = i
    · simpa [hij] using Expansion.coord (b i)
    · simp only [ite_eq_right hij]; exact Expansion.zero
  have hne : ∃ y, (M y).det ≠ 0 := by
    let B := (Fintype.card E : ℝ) * H + H + 1
    refine ⟨fun _ => B, det_ne_zero_of_sum_row_lt_diag fun i => ?_⟩
    have hbound (j : E) : |(c i j : ℝ)| ≤ (H : ℝ) := by
      have hh : |c i j| ≤ (H : ℤ) := by
        simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr (hc i j)
      exact_mod_cast hh
    calc
      _ ≤ ∑ _j : E, (H : ℝ) := by
        apply le_trans _ (sum_le_univ_sum_of_nonneg (s := univ.erase i)
          (fun _ : E => Nat.cast_nonneg H))
        apply sum_le_sum
        intro j hj
        simpa [M, (mem_erase.mp hj).1, Real.norm_eq_abs] using hbound j
      _ < _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, M, Matrix.of_apply, ite_true,
          Real.norm_eq_abs]
        have hh := le_trans (le_abs_self _) (hbound i)
        unfold B
        linarith [neg_le_abs ((c i i : ℝ) - ((Fintype.card E : ℝ) * H + H + 1))]
  have hzero : ∀ᶠ n in atTop, (M (tz (t n) (P (x n)))).det = 0 := by
    filter_upwards [he] with n hs
    let u (j : E) := mon j.val (x n)
    let j₀ : E := ⟨fun _ => 0, by simp⟩
    apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := u) (i := j₀)
    · funext i
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, sub_mul, sum_sub_distrib,
        ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, Pi.zero_apply, u]
      exact sub_eq_zero.mpr (hrow i _ _ hs)
    · rw [show u j₀ = 1 by simp [u, j₀, mon]]; exact one_mem _
  have ha : H + 1 ≤ 2 ^ (h + (d + 1) + 1) := by
    have hh : H ≤ 2 ^ (h + (d + 1)) := by
      rw [pow_add]; exact Nat.mul_le_mul_left _ (pow_bound _)
    rw [pow_succ]; have : 0 < 2 ^ (h + (d + 1)) := by positivity
    omega
  have hd := det_bound hn ha
  have hfin : (Fintype.card E).factorial * (H + 1) ^ Fintype.card E + 1 ≤
      2 ^ criticalBits (Fintype.card σ) d h := by
    change _ ≤ 2 ^ (N * (N + h + (d + 1) + 1) + 1)
    rw [pow_succ, show N + h + (d + 1) + 1 = N + (h + (d + 1) + 1) by omega]
    have : 0 < 2 ^ (N * (N + (h + (d + 1) + 1))) := by positivity
    omega
  apply (limit_bound (Expansion.det M hm) hne hz ht htp hy hzero).trans
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hfin) hz.le

private theorem maximum_bound {d h : ℕ} {P : (σ → ℝ) → ℝ} (hP : Expansion P d (2 ^ h))
    {S : Set (σ → ℝ)} (hc : IsCompact S) (hn : ∃ y ∈ S, 0 < P y)
    (hi : ∀ y ∈ S, 0 < P y → S ∈ 𝓝 y) (hS : ∀ y ∈ S, ∀ j, 0 ≤ y j) :
    ∃ y ∈ S, 1 ≤ P y * 2 ^ criticalBits (Fintype.card σ) d h := by
  classical
  obtain ⟨w, hw, hw'⟩ := hn
  obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn ⟨w, hw⟩ hP.continuous.continuousOn
  have hp : 0 < P y := hw'.trans_le (hmax hw)
  let t (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htp (n : ℕ) : 0 < t n := by unfold t; positivity
  let B (x : σ → ℝ) := (∑ j, x j ^ (d + 2)) / (d + 2 : ℝ)
  let F (n : ℕ) (x : σ → ℝ) := P x - t n * B x
  have hF (n : ℕ) : Continuous (F n) := by
    have h := hP.continuous
    unfold F B
    fun_prop
  choose x hx hm using fun n => hc.exists_isMaxOn ⟨w, hw⟩ (hF n).continuousOn
  have hlim : Tendsto (fun n => P (x n)) atTop (𝓝 (P y)) := by
    have hl : Tendsto (fun n => F n y) atTop (𝓝 (P y)) := by
      simpa [F] using (tendsto_const_nhds (x := P y) (f := atTop (α := ℕ))).sub
        (ht.mul_const (B y))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ (fun n => hmax (hx n))
    intro n
    apply (hm n hy).trans
    apply sub_le_self
    apply mul_nonneg (htp n).le
    exact div_nonneg (sum_nonneg fun j _ => pow_nonneg (hS _ (hx n) j) _) (by positivity)
  choose g hg hd using partial_expansion hP
  refine ⟨y, hy, critical_bound hP hg hp ht htp hlim ?_⟩
  filter_upwards [hlim.eventually (lt_mem_nhds hp)] with n hn
  intro i
  let U : ℝ → σ → ℝ := Function.update (x n) i
  have hu : Continuous U := continuous_const.update i continuous_id
  have hloc : IsLocalMax (F n ∘ U) (x n i) := by
    apply IsLocalMax.comp_continuous _ hu.continuousAt
    simpa [U] using (hm n).isLocalMax (hi _ (hx n) hn)
  have hB : HasDerivAt (fun u => B (U u)) (x n i ^ (d + 1)) (x n i) := by
    let a := ∑ j ∈ univ.erase i, x n j ^ (d + 2)
    have eq (u : ℝ) : B (U u) = (a + u ^ (d + 2)) / (d + 2 : ℝ) := by
      unfold B U
      rw [← sum_erase_add _ _ (mem_univ i), Function.update_self]
      congr 2
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    simp_rw [eq]
    convert ((hasDerivAt_pow (d + 2) (x n i)).const_add a).div_const (d + 2 : ℝ) using 1
    push_cast
    field_simp
  exact sub_eq_zero.mp (hloc.hasDerivAt_eq_zero ((hd i (x n)).sub (hB.const_mul (t n))))

private theorem mon_diff (e : σ → ℕ) {x y : σ → ℝ} {δ : ℝ}
    (hx : ∀ j, |x j| ≤ 1) (hy : ∀ j, |y j| ≤ 1) (hd : ∀ j, |x j - y j| ≤ δ) :
    |mon e x - mon e y| ≤ δ * ((∑ i, e i : ℕ) : ℝ) := by
  classical
  unfold mon
  generalize (univ : Finset σ) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, Nat.cast_add, mul_add]
    let X := ∏ i ∈ s, x i ^ e i
    let Y := ∏ i ∈ s, y i ^ e i
    have hX : |X| ≤ 1 := by
      unfold X
      rw [abs_prod]
      apply prod_le_one₀ (fun _ _ => abs_nonneg _)
      intro i _
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hx i)
    have hY : |y a ^ e a| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hy a)
    have hdiff : |x a ^ e a - y a ^ e a| ≤ δ * e a := by
      apply (abs_pow_sub_pow_le _ _ _).trans
      apply le_trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le (hx a) (hy a))))
      exact mul_le_mul_of_nonneg_right (hd a) (by positivity)
    rw [show x a ^ e a * X - y a ^ e a * Y =
      (x a ^ e a - y a ^ e a) * X + y a ^ e a * (X - Y) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hX).trans hdiff)
      ((mul_le_of_le_one_left (abs_nonneg _) hY).trans ih)

private theorem Expansion.diff {f : (σ → ℝ) → ℝ} {d H : ℕ} (hf : Expansion f d H)
    {x y : σ → ℝ} {δ : ℝ} (hx : ∀ j, |x j| ≤ 1) (hy : ∀ j, |y j| ≤ 1)
    (hδ : 0 ≤ δ) (hd : ∀ j, |x j - y j| ≤ δ) : |f x - f y| ≤ H * (δ * d) := by
  obtain ⟨I, fi, e, a, he, ha, hv⟩ := hf
  rw [hv, hv, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (Expansion.real_bound ha) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left ((mon_diff (e i) hx hy hd).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast he i) hδ)) (abs_nonneg _)

private def precision (k n d h : ℕ) := h + d + n * h + criticalBits k (n * d) (n * h)

private theorem strict_sample {ι : Type} [Fintype ι] {d h : ℕ}
    {p : ι → (σ → ℝ) → ℝ} (hp : ∀ i, Expansion (p i) d (2 ^ h))
    (hb : ∀ x, (∀ i, 0 < p i x) → ∀ j, 0 < x j ∧ x j < 1)
    (hex : ∃ x, ∀ i, 0 < p i x) :
    let Q := 2 ^ precision (Fintype.card σ) (Fintype.card ι) d h
    ∃ a : σ → ℕ, (∀ j, a j ≤ Q) ∧ ∀ i, 0 < p i (fun j => (a j : ℝ) / Q) := by
  classical
  let n := Fintype.card ι
  let b := criticalBits (Fintype.card σ) (n * d) (n * h)
  let Q := 2 ^ (h + d + n * h + b)
  have hQ : (0 : ℝ) < Q := by unfold Q; positivity
  let P (x : σ → ℝ) := ∏ i, p i x
  have hP : Expansion P (n * d) (2 ^ (n * h)) := by
    simpa [P, n, ← pow_mul, mul_comm h] using Expansion.prod (p := p) univ (fun i _ => hp i)
  let S : Set (σ → ℝ) := Set.Icc 0 1 ∩ {x | ∀ i, 0 ≤ p i x}
  have hs (x) (hx : ∀ i, 0 < p i x) : x ∈ S :=
    ⟨⟨fun j => (hb x hx j).1.le, fun j => (hb x hx j).2.le⟩, fun i => (hx i).le⟩
  have hc : IsCompact S := by
    apply isCompact_Icc.inter_right
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hp i).continuous
  obtain ⟨w, hw⟩ := hex
  have hi (x) (hx : x ∈ S) (hx' : 0 < P x) : S ∈ 𝓝 x := by
    have hpos (i) : 0 < p i x := (hx.2 i).lt_of_ne fun h => hx'.ne'
      (prod_eq_zero (mem_univ i) h.symm)
    have he : ∀ᶠ y in 𝓝 x, ∀ i, 0 < p i y := eventually_all.mpr fun i =>
      (hp i).continuous.continuousAt.eventually (lt_mem_nhds (hpos i))
    exact he.mono hs
  obtain ⟨x, hx, hm⟩ := maximum_bound hP hc ⟨w, hs w hw, prod_pos fun i _ => hw i⟩ hi
    (fun _ hx => hx.1.1)
  have hxx (j) : |x j| ≤ 1 := by rw [abs_of_nonneg (hx.1.1 j)]; exact hx.1.2 j
  let a (j : σ) := ⌊x j * Q⌋₊
  let y (j : σ) := (a j : ℝ) / Q
  have ha (j) : (a j : ℝ) ≤ x j * Q := Nat.floor_le (mul_nonneg (hx.1.1 j) hQ.le)
  have hle (j) : y j ≤ x j := (div_le_iff₀ hQ).mpr (ha j)
  have hy (j) : |y j| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hQ.le)]
    exact (hle j).trans (hx.1.2 j)
  have he (j) : |x j - y j| ≤ 1 / (Q : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hle j)), le_div_iff₀ hQ, sub_mul,
      show y j * (Q : ℝ) = a j from div_mul_cancel₀ _ hQ.ne']
    exact (sub_le_iff_le_add').mpr (Nat.lt_floor_add_one _).le
  refine ⟨a, fun j => ?_, fun i => ?_⟩
  · have h := (ha j).trans (mul_le_of_le_one_left hQ.le (hx.1.2 j))
    change a j ≤ Q
    exact_mod_cast h
  · change 0 < p i y
    have hm' : 1 ≤ p i x * (2 : ℝ) ^ (n * h) * 2 ^ b := by
      apply hm.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold P
      rw [← mul_prod_erase _ _ (mem_univ i)]
      apply mul_le_mul_of_nonneg_left _ (hx.2 i)
      calc
        _ ≤ ∏ _j ∈ univ.erase i, (2 : ℝ) ^ h := by
          apply Finset.prod_le_prod₀ (fun j _ => hx.2 j)
          intro j _
          exact (le_abs_self _).trans (by exact_mod_cast (hp j).bound hxx)
        _ ≤ _ := by
          rw [prod_const, ← pow_mul, mul_comm n]
          apply pow_le_pow_right₀ (by norm_num)
          exact Nat.mul_le_mul_left _ (by simp [n])
    by_contra! hn
    have hd := ((le_abs_self _).trans ((hp i).diff hxx hy (by positivity) he))
    have hdx : p i x * Q ≤ (2 : ℝ) ^ h * d := by
      push_cast at hd
      apply (le_div_iff₀ hQ).mp
      apply (show p i x ≤ p i x - p i y by linarith).trans
      apply hd.trans
      exact le_of_eq (by ring)
    have hlt : (d : ℝ) < 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self (n := d))
    have hx' := hdx.trans_lt (mul_lt_mul_of_pos_left hlt (by positivity))
    unfold Q at hx'
    push_cast at hx'
    rw [pow_add, pow_add, pow_add] at hx'
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ (2 : ℝ)^h * 2^d)))
      (by convert hx' using 1 <;> ring)

private theorem Expansion.clear {d h : ℕ} {f : (σ → ℝ) → ℝ} (hf : Expansion f d (2 ^ h))
    {q : ℕ} {a : σ → ℕ} (ha : ∀ j, a j ≤ 2 ^ q)
    (hpos : 0 < f (fun j => (a j : ℝ) / (2 : ℝ) ^ q)) :
    ∃ v : ℕ, v ≤ 2 ^ (h + q * d) ∧
      (v : ℝ) = f (fun j => (a j : ℝ) / (2 : ℝ) ^ q) * ((2 : ℝ) ^ q) ^ d := by
  let x (j) := (a j : ℝ) / (2 : ℝ) ^ q
  have hx (j) : |x j| ≤ 1 := by
    unfold x
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast ha j
  have hl := (le_abs_self _).trans (hf.bound hx)
  obtain ⟨I, fi, e, c, he, -, hv⟩ := hf
  let z := ∑ i, c i * (∏ j, (a j : ℤ) ^ e i j) * ((2 : ℤ)^q) ^ (d - ∑ j, e i j)
  have hz : (z : ℝ) = f x * ((2 : ℝ)^q)^d := by
    unfold z
    rw [hv, sum_mul, Int.cast_sum]
    apply sum_congr rfl
    intro i _
    simp only [mon, x, div_pow, prod_div_distrib, prod_pow_eq_pow_sum, Int.cast_mul,
      Int.cast_prod, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    conv_rhs => rhs; rw [← Nat.sub_add_cancel (he i), pow_add]
    field_simp
  have hn : 0 ≤ z := by
    suffices (0 : ℝ) ≤ z by exact_mod_cast this
    rw [hz]
    exact mul_nonneg hpos.le (by positivity)
  refine ⟨z.toNat, ?_, ?_⟩
  · have hu : (z : ℝ) ≤ 2 ^ (h + q * d) := by
      rw [hz, pow_add, pow_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hl
    exact Int.toNat_le.mpr (by exact_mod_cast hu)
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
    exact hz

/-! ## Eliminate the linear variables -/

variable {I J : Type} [Fintype I] [Fintype J]

private def rows (A : Matrix I J ℝ) (T : Finset I) : Matrix T J ℝ :=
  Matrix.of fun i j => A i.val j

private theorem tight_rows {I : Type} [Finite I] (A : Matrix I J ℝ)
    (hx : ∃ x, ∀ i, 0 < A.mulVec x i)
    (hid : ∀ j, ∃ i, ∀ v, A.mulVec v i = v j) :
    ∃ (T : Finset I) (x : J → ℝ), (∀ i, 0 < A.mulVec x i) ∧
      (rows A T).mulVec x = 1 ∧ Function.Injective (rows A T).mulVec := by
  classical
  let _ := Fintype.ofFinite I
  let feas (x : J → ℝ) := ∀ i, 1 ≤ A.mulVec x i
  let tight (x : J → ℝ) := univ.filter fun i => A.mulVec x i = 1
  let sets := univ.filter fun T => ∃ x, feas x ∧ tight x = T
  have hs : sets.Nonempty := by
    obtain ⟨x, hx⟩ := hx
    have he : ∃ y, feas y := by
      cases isEmpty_or_nonempty I with
      | inl hi => exact ⟨x, fun i => isEmptyElim i⟩
      | inr hi =>
        obtain ⟨i, -, hm⟩ := univ.exists_min_image (A.mulVec x) univ_nonempty
        refine ⟨(A.mulVec x i)⁻¹ • x, fun j => ?_⟩
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, le_inv_mul_iff₀ (hx i), mul_one]
        exact hm j (mem_univ _)
    obtain ⟨y, hy⟩ := he
    exact ⟨tight y, mem_filter.mpr ⟨mem_univ _, y, hy, rfl⟩⟩
  obtain ⟨T, ht, hm⟩ := sets.exists_max_image Finset.card hs
  obtain ⟨x, hx, rfl⟩ := (mem_filter.mp ht).2
  refine ⟨tight x, x, fun i => zero_lt_one.trans_le (hx i), ?_, ?_⟩
  · exact funext fun i => (mem_filter.mp i.property).2
  have noDecrease (v : J → ℝ) (hv : (rows A (tight x)).mulVec v = 0) : ∀ j, 0 ≤ v j := by
    intro j
    by_contra! hn
    let s := univ.filter fun i => A.mulVec v i < 0
    let ratio (i : I) := (A.mulVec x i - 1) / (-A.mulVec v i)
    obtain ⟨l, hl⟩ := hid j
    have hne : s.Nonempty := ⟨l, mem_filter.mpr ⟨mem_univ _, (hl v).trans_lt hn⟩⟩
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image ratio hne
    have hi' := (mem_filter.mp hi).2
    have hr : 0 ≤ ratio i := div_nonneg (sub_nonneg.mpr (hx i)) (neg_nonneg.mpr hi'.le)
    let y := x + ratio i • v
    have eq (k) : A.mulVec y k = A.mulVec x k + ratio i * A.mulVec v k := by
      simp [y, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hy : feas y := by
      intro k
      rw [eq]
      by_cases hk : A.mulVec v k < 0
      · have hl := (le_div_iff₀ (neg_pos.mpr hk)).mp (hmin k (mem_filter.mpr ⟨mem_univ _, hk⟩))
        linarith
      · exact (hx k).trans (le_add_of_nonneg_right (mul_nonneg hr (le_of_not_gt hk)))
    have hzero (k) (hk : k ∈ tight x) : A.mulVec v k = 0 := congrFun hv ⟨k, hk⟩
    have hsub : tight x ⊆ tight y := by
      intro k hk
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [eq, hzero k hk, mul_zero, add_zero]
      exact (mem_filter.mp hk).2
    have hiy : i ∈ tight y := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [eq]
      have hi0 : A.mulVec v i ≠ 0 := hi'.ne
      unfold ratio
      field_simp
      ring
    exact (card_lt_card (ssubset_iff_of_subset hsub |>.mpr
      ⟨i, hiy, fun hi => hi'.ne (hzero i hi)⟩)).not_ge
      (hm (tight y) (mem_filter.mpr ⟨mem_univ _, y, hy, rfl⟩))
  intro u v huv
  funext j
  exact le_antisymm
    (sub_nonneg.mp (noDecrease (v - u) (by rw [Matrix.mulVec_sub, huv, sub_self]) j))
    (sub_nonneg.mp (noDecrease (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]) j))

private def gram (B : Matrix I J ℝ) := B.transpose * B

private def coordinates [DecidableEq J] (B : Matrix I J ℝ) : J → ℝ :=
  (gram B).det • (gram B).cramer (B.transpose.mulVec 1)

private theorem coordinates_eq [DecidableEq J] {B : Matrix I J ℝ} {x : J → ℝ}
    (hx : B.mulVec x = 1) (hb : Function.Injective B.mulVec) :
    ∃ r : ℝ, 0 < r ∧ coordinates B = r • x := by
  have hinj : Function.Injective (gram B).mulVec := by
    change Function.Injective (B.transpose * B).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
    exact hb
  have hd : (gram B).det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))
  have hcr : (gram B).cramer (B.transpose.mulVec 1) = (gram B).det • x := by
    apply hinj
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, gram, ← Matrix.mulVec_mulVec, hx]
  exact ⟨_, mul_self_pos.mpr hd, by rw [coordinates, hcr, smul_smul]⟩

private def detBits (m n : ℕ) := n * (n + (m + 4))

private theorem coordinates_expansion [DecidableEq J] (B : (σ → ℝ) → Matrix I J ℝ)
    (hB : ∀ i j, Expansion (fun s => B s i j) 1 4) (m : ℕ) (hm : Fintype.card I ≤ m)
    (j : J) : Expansion (fun s => coordinates (B s) j) (Fintype.card J * 2 + Fintype.card J * 2)
      (2 ^ (detBits m (Fintype.card J) + detBits m (Fintype.card J))) := by
  let n := Fintype.card J
  have hg (l k : J) : Expansion (fun s => gram (B s) l k) 2 (2 ^ (m + 4)) := by
    have h := Expansion.sum (p := fun i s => B s i l * B s i k) univ fun i _ =>
      (hB i l).mul (hB i k)
    apply h.mono le_rfl
    rw [card_univ, pow_add]
    exact Nat.mul_le_mul_right 16 (hm.trans (pow_bound m))
  have hb (l : J) : Expansion (fun s => (B s).transpose.mulVec 1 l) 2 (2 ^ (m + 4)) := by
    have h := Expansion.sum (p := fun i s => B s i l) univ fun i _ => hB i l
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply, mul_one]
    apply h.mono (by decide)
    rw [card_univ, pow_add]
    exact Nat.mul_le_mul (hm.trans (pow_bound m)) (by decide)
  let A (s : σ → ℝ) := (gram (B s)).updateCol j ((B s).transpose.mulVec 1)
  have hA (l k : J) : Expansion (fun s => A s l k) 2 (2 ^ (m + 4)) := by
    by_cases hk : k = j
    · simpa only [A, Matrix.updateCol_apply, ite_eq_left hk] using hb l
    · simpa only [A, Matrix.updateCol_apply, ite_eq_right hk] using hg l k
  have hdet := det_bound (le_refl n) (le_refl (2 ^ (m + 4)))
  simp only [coordinates, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply]
  rw [pow_add]
  exact ((Expansion.det (fun s => gram (B s)) hg).mono le_rfl hdet).mul
    ((Expansion.det A hA).mono le_rfl hdet)

private def coordDeg (n : ℕ) := n * 2 + n * 2
private def coordBits (m n : ℕ) := detBits m n + detBits m n
private def gridBits (k r m n : ℕ) :=
  precision k (r + m) (1 + coordDeg n) (n + (2 + coordBits m n))
private def witnessBits (k r m n : ℕ) :=
  gridBits k r m n + (coordBits m n + gridBits k r m n * coordDeg n)

private theorem small_positive {K : Type} [Fintype K] (A : (σ → ℝ) → Matrix I J ℝ)
    (hA : ∀ i j, Expansion (fun s => A s i j) 1 4)
    (hid : ∀ s j, ∃ i, ∀ v, (A s).mulVec v i = v j)
    (p : K → (σ → ℝ) → ℝ) (hp : ∀ i, Expansion (p i) 1 2)
    (hb : ∀ s, (∀ i, 0 < p i s) → ∀ j, 0 < s j ∧ s j < 1)
    (hex : ∃ s x, (∀ i, 0 < p i s) ∧ ∀ i, 0 < (A s).mulVec x i) :
    let q := gridBits (Fintype.card σ) (Fintype.card K) (Fintype.card I) (Fintype.card J)
    ∃ (a : σ → ℕ) (v : J → ℕ), (∀ j, a j ≤ 2 ^ q) ∧
      (∀ j, v j ≤ 2 ^ (coordBits (Fintype.card I) (Fintype.card J) +
        q * coordDeg (Fintype.card J))) ∧
      (∀ i, 0 < p i (fun j => (a j : ℝ) / 2 ^ q)) ∧
      ∀ i, 0 < (A (fun j => (a j : ℝ) / 2 ^ q)).mulVec (fun j => (v j : ℝ)) i := by
  classical
  let m := Fintype.card I
  let n := Fintype.card J
  let q := gridBits (Fintype.card σ) (Fintype.card K) m n
  obtain ⟨s, x, hp0, ha0⟩ := hex
  obtain ⟨T, y, hy, ht, hi⟩ := tight_rows (A s) ⟨x, ha0⟩ (hid s)
  let B (z) := rows (A z) T
  let C (z) := coordinates (B z)
  have hc (j) : Expansion (fun z => C z j) (coordDeg n) (2 ^ coordBits m n) :=
    coordinates_expansion B (fun i l => hA i.val l) m
      (by simpa [m] using (card_le_univ T)) j
  let f : K ⊕ I → (σ → ℝ) → ℝ := Sum.elim p (fun i z => (A z).mulVec (C z) i)
  have hf (i) : Expansion (f i) (1 + coordDeg n) (2 ^ (n + (2 + coordBits m n))) := by
    cases i with
    | inl i =>
      apply (hp i).mono (Nat.le_add_right ..)
      exact le_self_pow₀ (by decide) (by omega)
    | inr i =>
      have h := Expansion.sum (p := fun j z => A z i j * C z j) univ
        (fun j _ => (hA i j).mul (hc j))
      apply h.mono le_rfl
      rw [card_univ, pow_add, pow_add]
      exact Nat.mul_le_mul_right _ (pow_bound n)
  have hpos : ∀ i, 0 < f i s := by
    obtain ⟨r, hr, he⟩ := coordinates_eq ht hi
    rintro (i | i)
    · exact hp0 i
    · change 0 < (A s).mulVec (coordinates (rows (A s) T)) i
      rw [he, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_pos hr (hy i)
  obtain ⟨a, ha, htest⟩ := strict_sample hf (fun z hz => hb z fun i => hz (.inl i)) ⟨s, hpos⟩
  rw [Fintype.card_sum] at ha htest
  change ∀ j, a j ≤ 2 ^ q at ha
  let u (j) := (a j : ℝ) / 2 ^ q
  have he (i) : 0 < f i u := by
    specialize htest i
    push_cast at htest
    exact htest
  have hcpos (j) : 0 < C u j := by
    obtain ⟨i, hi⟩ := hid u j
    rw [← hi (C u)]
    exact he (.inr i)
  choose v hv heq using fun j => (hc j).clear ha (hcpos j)
  refine ⟨a, v, ha, hv, fun i => he (.inl i), fun i => ?_⟩
  have hvec : (fun j => (v j : ℝ)) = ((2 : ℝ)^q) ^ coordDeg n • C u := by
    funext j
    exact (heq j).trans (mul_comm _ _)
  change 0 < (A u).mulVec (fun j => (v j : ℝ)) i
  rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_pos (by positivity) (he (.inr i))

/-! ## Keeping the order of crossings

For two lines the height difference at an endpoint has the form
`x i - x j + (s l - s r) * x w`. We keep every strict comparison of this form, including
ordinary comparisons when the two slope indices agree. Equal intercepts or slopes use a
common index in the output, so collinear segments stay collinear.
-/

private def rep {α : Type} (x : α → ℝ) (i : α) :=
  Classical.choose (show ∃ j, x j = x i from ⟨i, rfl⟩)

private theorem rep_eq {α : Type} (x : α → ℝ) (i : α) : x (rep x i) = x i :=
  Classical.choose_spec (show ∃ j, x j = x i from ⟨i, rfl⟩)

private theorem rep_congr {α : Type} {x : α → ℝ} {i j : α} (h : x i = x j) :
    rep x i = rep x j := by
  let f (y : Set.range x) := Classical.choose y.property
  exact congrArg f (show (⟨x i, i, rfl⟩ : Set.range x) = ⟨x j, j, rfl⟩ from Subtype.ext h)

private def recordBits (k n : ℕ) := witnessBits k (k + (k + k * k))
  (n + n * (n * (n * (k * k)))) n

private theorem compress [Nonempty σ] (s : σ → ℝ) (x : J → ℝ)
    (hs : ∀ i, 0 < s i ∧ s i < 1) (hx : ∀ j, 0 < x j) :
    ∃ (Q : ℕ) (a : σ → ℕ) (v : J → ℕ),
      0 < Q ∧ Q ≤ 2 ^ recordBits (Fintype.card σ) (Fintype.card J) ∧
      (∀ i, a i ≤ Q) ∧ (∀ j, v j ≤ 2 ^ recordBits (Fintype.card σ) (Fintype.card J)) ∧
      let z := fun i => (a i : ℝ) / Q
      let y := fun i => (v i : ℝ)
      (∀ i j, s i = s j → z i = z j) ∧ (∀ i j, s i < s j → z i < z j) ∧
      (∀ i j, x i = x j → y i = y j) ∧ (∀ i j, x i < x j → y i < y j) ∧
      ∀ i j w l r, 0 < x i - x j + (s l - s r) * x w →
        0 < y i - y j + (z l - z r) * y w := by
  classical
  let K := σ ⊕ σ ⊕ σ × σ
  let p (i : K) (z : σ → ℝ) : ℝ := match i with
    | .inl l => z l
    | .inr (.inl l) => 1 - z l
    | .inr (.inr (l, r)) => if s l < s r then z r - z l else 1
  have hp (i) : Expansion (p i) 1 2 := by
    have hone := (Expansion.one (σ := σ)).mono (Nat.zero_le 1) le_rfl
    rcases i with i | i | ⟨l, r⟩
    · exact (Expansion.coord i).mono le_rfl (by decide)
    · exact hone.sub (Expansion.coord i)
    · by_cases h : s l < s r
      · simpa [p, h] using (Expansion.coord r).sub (Expansion.coord l)
      · simpa [p, h] using hone.mono le_rfl (by decide : 1 ≤ 2)
  have hp0 (i) : 0 < p i s := by
    rcases i with i | i | ⟨l, r⟩
    · exact (hs i).1
    · exact sub_pos.mpr (hs i).2
    · simp only [p]; split <;> simp_all only [sub_pos, zero_lt_one]
  let R := J ⊕ J × J × J × σ × σ
  let row (z : σ → ℝ) (b : R) : J → ℝ := match b with
    | .inl j => Pi.single j 1
    | .inr (i, j, w, l, r) =>
      if 0 < x i - x j + (s l - s r) * x w then
        Pi.single i 1 - Pi.single j 1 + Pi.single w (z l - z r)
      else Pi.single i 1
  let A (z) : Matrix R J ℝ := Matrix.of (row z)
  have hid (z : σ → ℝ) (j : J) (v) : (A z).mulVec v (.inl j) = v j := by
    change (Pi.single j 1) ⬝ᵥ v = v j
    simp
  have hrow (i j w l r) (h : 0 < x i - x j + (s l - s r) * x w) (z v) :
      (A z).mulVec v (.inr (i,j,w,l,r)) = v i - v j + (z l - z r) * v w := by
    change row z (.inr (i, j, w, l, r)) ⬝ᵥ v = _
    simp [row, h, add_dotProduct, sub_dotProduct]
  have hA (i j) : Expansion (fun z => A z i j) 1 4 := by
    have h1 (i : J) : Expansion (fun _ : σ → ℝ => (Pi.single i 1 : J → ℝ) j) 1 1 := by
      by_cases h : j = i
      · simpa [h] using (Expansion.one (σ := σ)).mono (Nat.zero_le 1) le_rfl
      · simp only [Pi.single_eq_of_ne h]; exact Expansion.zero
    change Expansion (fun z => row z i j) _ _
    rcases i with i | ⟨u, v, w, l, r⟩
    · exact (h1 i).mono le_rfl (by decide)
    · by_cases h : 0 < x u - x v + (s l - s r) * x w
      · have he : Expansion (fun z : σ → ℝ => (Pi.single w (z l - z r) : J → ℝ) j) 1 2 := by
          by_cases e : j = w
          · simpa [e] using (Expansion.coord l).sub (Expansion.coord r)
          · simp only [Pi.single_eq_of_ne e]; exact Expansion.zero
        simpa only [row, ite_eq_left h, Pi.add_apply, Pi.sub_apply] using ((h1 u).sub (h1 v)).add he
      · simpa only [row, ite_eq_right h] using (h1 u).mono le_rfl (by decide : 1 ≤ 4)
  have h0 (i) : 0 < (A s).mulVec x i := by
    rcases i with i | ⟨u, v, w, l, r⟩
    · rw [hid]; exact hx i
    · by_cases h : 0 < x u - x v + (s l - s r) * x w
      · rw [hrow _ _ _ _ _ h]; exact h
      · change 0 < row s (.inr (u, v, w, l, r)) ⬝ᵥ x
        simpa [row, h] using hx u
  obtain ⟨a, v, ha, hv, ht, hu⟩ := small_positive A hA (fun z j => ⟨.inl j, hid z j⟩) p hp
    (fun z hz i => ⟨hz (.inl i), sub_pos.mp (hz (.inr (.inl i)))⟩) ⟨s, x, hp0, h0⟩
  let q := gridBits (Fintype.card σ) (Fintype.card K) (Fintype.card R) (Fintype.card J)
  let z (i) := (a i : ℝ) / 2 ^ q
  have hq : recordBits (Fintype.card σ) (Fintype.card J) = q +
      (coordBits (Fintype.card R) (Fintype.card J) + q * coordDeg (Fintype.card J)) := by
    simp [recordBits, witnessBits, R, K, q, Fintype.card_sum, Fintype.card_prod]
  have hcomp (i j w l r) (h : 0 < x i - x j + (s l - s r) * x w) :
      0 < (v (rep x i) : ℝ) - v (rep x j) + (z (rep s l) - z (rep s r)) * v (rep x w) := by
    have hh := hu (.inr (rep x i, rep x j, rep x w, rep s l, rep s r))
    rw [hrow _ _ _ _ _ (by simpa only [rep_eq] using h)] at hh
    exact hh
  refine ⟨2 ^ q, a ∘ rep s, v ∘ rep x, by positivity, ?_, fun i => ha _, fun j => ?_, ?_⟩
  · rw [hq]; gcongr; omega
  · rw [hq]
    exact (hv _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  · simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]
    refine ⟨fun i j h => by rw [rep_congr h], ?_, fun i j h => by rw [rep_congr h], ?_, hcomp⟩
    · intro i j h
      have hh := ht (.inr (.inr (rep s i, rep s j)))
      simp only [p, rep_eq, ite_eq_left h, sub_pos] at hh
      exact hh
    · intro i j h
      let l := Classical.arbitrary σ
      simpa [sub_pos] using hcomp j i i l l (by simpa [sub_pos] using h)

/-! ## Closed segments and strict margins -/

private def meet (s c l r t d u v : ℝ) : Prop :=
  ∃ w : ℝ, l ≤ w ∧ w ≤ r ∧ u ≤ w ∧ w ≤ v ∧ s * w + c = t * w + d

private theorem meet_comm {s c l r t d u v : ℝ} :
    meet s c l r t d u v ↔ meet t d u v s c l r := by
  unfold meet
  exact exists_congr fun _ => by rw [eq_comm (a := s * _ + c)]; tauto

private theorem segment_iff {l r s c x y : ℝ} (h : l < r) :
    (x, y) ∈ SimpleGraph.Segment (l, s * l + c) (r, s * r + c) ↔
      l ≤ x ∧ x ≤ r ∧ y = s * x + c := by
  change (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = l + t * (r - l) ∧
    y = s * l + c + t * (s * r + c - (s * l + c))) ↔ _
  have hr : 0 < r - l := sub_pos.mpr h
  constructor
  · rintro ⟨t, ht, h1, rfl, rfl⟩
    exact ⟨by nlinarith, by nlinarith, by ring⟩
  · rintro ⟨hl, hx, rfl⟩
    refine ⟨(x - l) / (r - l), div_nonneg (sub_nonneg.mpr hl) hr.le,
      (div_le_iff₀ hr).mpr (by linarith), ?_, ?_⟩ <;> field_simp <;> ring

private theorem meet_iff {s c l r t d u v : ℝ} (hl : l < r) (hu : u < v) :
    (SimpleGraph.Segment (l, s * l + c) (r, s * r + c) ∩
      SimpleGraph.Segment (u, t * u + d) (v, t * v + d)).Nonempty ↔ meet s c l r t d u v := by
  constructor
  · rintro ⟨⟨x, y⟩, ha, hb⟩
    obtain ⟨h1, h2, h3⟩ := (segment_iff hl).mp ha
    obtain ⟨h4, h5, h6⟩ := (segment_iff hu).mp hb
    exact ⟨x, h1, h2, h4, h5, h3.symm.trans h6⟩
  · rintro ⟨x, h1, h2, h3, h4, h5⟩
    exact ⟨(x, s * x + c), (segment_iff hl).mpr ⟨h1, h2, rfl⟩,
      (segment_iff hu).mpr ⟨h3, h4, h5⟩⟩

private theorem parallel {s c l r t d u v : ℝ} (h : s = t) (hl : l < r) (hu : u < v) :
    meet s c l r t d u v ↔ c = d ∧ l ≤ v ∧ u ≤ r := by
  subst t
  constructor
  · rintro ⟨w, h1, h2, h3, h4, h5⟩
    exact ⟨add_left_cancel h5, h1.trans h4, h3.trans h2⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨max l u, le_max_left .., max_le hl.le h2, le_max_right .., max_le h1 hu.le, rfl⟩

private def margin (s c t d w : ℝ) := c - d + (s - t) * w

private theorem crossing {s c l r t d u v : ℝ} (h : t < s) :
    meet s c l r t d u v ↔ 0 ≤ margin t d s c l ∧ 0 ≤ margin s c t d r ∧
      0 ≤ margin t d s c u ∧ 0 ≤ margin s c t d v := by
  have hp := sub_pos.mpr h
  unfold margin
  constructor
  · rintro ⟨x, h1, h2, h3, h4, he⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(d - c) / (s - t), (le_div_iff₀ hp).mpr (by nlinarith),
      (div_le_iff₀ hp).mpr (by nlinarith), (le_div_iff₀ hp).mpr (by nlinarith),
      (div_le_iff₀ hp).mpr (by nlinarith), ?_⟩
    field_simp
    ring

private theorem extend_margin (a b : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < b → (0 ≤ a → 0 < a + b * ε) ∧ (a < 0 → a + b * ε < 0) := by
  have hlim : Tendsto (fun ε => a + b * ε) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (f := fun ε : ℝ => a + b * ε) (s := Set.Ioi 0)
      (show ContinuousAt (fun ε : ℝ => a + b * ε) 0 by fun_prop))
  by_cases ha : a < 0
  · filter_upwards [hlim.eventually (gt_mem_nhds ha)] with ε he
    exact fun _ => ⟨fun h => (ha.not_ge h).elim, fun _ => he⟩
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact fun hb => ⟨fun h => add_pos_of_nonneg_of_pos h (mul_pos hb he), fun h => (ha h).elim⟩

private theorem upper {I : Type} [Finite I] (f : I → ℝ) : ∃ b : ℝ, 0 < b ∧ ∀ i, |f i| < b := by
  let _ := Fintype.ofFinite I
  let b := ∑ i, |f i|
  have hn : 0 ≤ b := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨b + 1, by linarith, fun i => ?_⟩
  exact lt_add_of_le_of_pos (single_le_sum (f := fun j => |f j|)
    (fun _ _ => abs_nonneg _) (mem_univ i)) one_pos

private def robust (a b : ℝ) := (0 ≤ a → 0 < b) ∧ (a < 0 → b < 0)

private theorem robust.test {a b c : ℝ} (h : robust a b) (hp : 0 < b → 0 < c)
    (hn : b < 0 → c < 0) : 0 ≤ a ↔ 0 ≤ c :=
  ⟨fun ha => (hp (h.1 ha)).le, fun hc => le_of_not_gt fun ha => (hn (h.2 ha)).not_ge hc⟩

private theorem robust.scale {a b r : ℝ} (h : robust a b) (hr : 0 < r) : robust a (b / r) :=
  ⟨fun ha => div_pos (h.1 ha) hr, fun ha => div_neg_of_neg_of_pos (h.2 ha) hr⟩

private theorem expansion_size {I : Type} [Finite I] (s c l r : I → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ i j, robust (r j - l i) (r j - l i + 2 * ε)) ∧
      ∀ i j u, s j < s i →
        robust (margin (s j) (c j) (s i) (c i) (l u))
          (margin (s j) (c j) (s i) (c i) (l u) + (s i - s j) * ε) ∧
        robust (margin (s i) (c i) (s j) (c j) (r u))
          (margin (s i) (c i) (s j) (c j) (r u) + (s i - s j) * ε) := by
  apply Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ))
  refine (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and
    (Filter.Eventually.and ?_ ?_)
  · exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (extend_margin (r j - l i) 2).mono fun _ h => h (by norm_num)
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun u => ?_
    filter_upwards [extend_margin (margin (s j) (c j) (s i) (c i) (l u)) (s i - s j),
      extend_margin (margin (s i) (c i) (s j) (c j) (r u)) (s i - s j)] with ε hl hr
    exact fun h => ⟨hl (sub_pos.mpr h), hr (sub_pos.mpr h)⟩

private def drawingBits (k n : ℕ) := recordBits k (n + (n + n))

private theorem short_drawing [Nonempty σ] (s : σ → ℝ) (b : I → σ) (c l r : I → ℝ)
    (hlr : ∀ i, l i < r i) :
    let H := 2 ^ drawingBits (Fintype.card σ) (Fintype.card I)
    ∃ (Q : ℕ) (a : σ → ℕ) (C L R : I → ℕ), 0 < Q ∧ Q ≤ H ∧ (∀ j, a j ≤ Q) ∧
      (∀ i, L i < R i ∧ R i ≤ H ∧ C i ≤ H) ∧
      ∀ i j, meet (s (b i)) (c i) (l i) (r i) (s (b j)) (c j) (l j) (r j) ↔
        meet (a (b i) / (Q : ℝ)) (C i) (L i) (R i) (a (b j) / (Q : ℝ)) (C j) (L j) (R j) := by
  classical
  obtain ⟨ε, hε, ho, he⟩ := expansion_size (s ∘ b) c l r
  obtain ⟨M, hM, hms⟩ := upper s
  obtain ⟨D, -, hdl⟩ := upper l
  let T := D + ε
  let u (j) := (s j + M) / (2 * M)
  have h2 : 0 < 2 * M := by positivity
  have hu (j) : 0 < u j ∧ u j < 1 := by
    obtain ⟨h1, h2'⟩ := abs_lt.mp (hms j)
    exact ⟨div_pos (by linarith) h2, (div_lt_iff₀ h2).mpr (by linarith)⟩
  have um {i j} (h : s i < s j) : u i < u j :=
    div_lt_div_of_pos_right (by linarith) h2
  let C (i) := c i / (2 * M) - u (b i) * T
  obtain ⟨Y, -, hy⟩ := upper C
  let J := I ⊕ I ⊕ I
  let ci (i : I) : J := .inl i
  let li (i : I) : J := .inr (.inl i)
  let ri (i : I) : J := .inr (.inr i)
  let x : J → ℝ := Sum.elim (fun i => C i + Y)
    (Sum.elim (fun i => l i - ε + T) (fun i => r i + ε + T))
  have hx (j) : 0 < x j := by
    rcases j with i | i | i
    · change 0 < C i + Y
      linarith [(abs_lt.mp (hy i)).1]
    · change 0 < l i - ε + (D + ε)
      linarith [(abs_lt.mp (hdl i)).1]
    · change 0 < r i + ε + (D + ε)
      linarith [(abs_lt.mp (hdl i)).1, hlr i]
  obtain ⟨Q, a, v, hQ, hQb, ha, hv, hse, hsl, hxe, hxl, hc⟩ := compress u x hu hx
  let z (i) := (a (b i) : ℝ) / Q
  let y (j) := (v j : ℝ)
  have width (i) : y (li i) < y (ri i) := by
    apply hxl
    change l i - ε + T < r i + ε + T
    linarith [hlr i]
  have gap (i j) : l i ≤ r j ↔ y (li i) ≤ y (ri j) := by
    rw [← sub_nonneg, ← sub_nonneg (a := y (ri j))]
    apply (ho i j).test
    · intro h
      exact sub_pos.mpr (hxl _ _ (show l i - ε + T < r j + ε + T by linarith))
    · intro h
      exact sub_neg.mpr (hxl _ _ (show r j + ε + T < l i - ε + T by linarith))
  have hm (i j w) (d : ℝ)
      (h : robust d (margin (u (b i)) (x (ci i)) (u (b j)) (x (ci j)) (x w))) :
      0 ≤ d ↔ 0 ≤ margin (z i) (y (ci i)) (z j) (y (ci j)) (y w) := by
    apply h.test (hc (ci i) (ci j) w (b i) (b j))
    intro hn
    have hv := hc (ci j) (ci i) w (b j) (b i) (by unfold margin at hn; linarith)
    dsimp only at hv ⊢
    linarith
  have cross (i j : I) (h : s (b j) < s (b i)) :
      meet (s (b i)) (c i) (l i) (r i) (s (b j)) (c j) (l j) (r j) ↔
      meet (z i) (y (ci i)) (y (li i)) (y (ri i)) (z j) (y (ci j)) (y (li j)) (y (ri j)) := by
    have left (w) : 0 ≤ margin (s (b j)) (c j) (s (b i)) (c i) (l w) ↔
        0 ≤ margin (z j) (y (ci j)) (z i) (y (ci i)) (y (li w)) := by
      apply hm j i
      have step := (he i j w h).1.scale h2
      simp only [Function.comp_apply] at step
      convert step using 1
      simp only [margin, x, ci, li, Sum.elim_inl, Sum.elim_inr, C, u]
      ring
    have right (w) : 0 ≤ margin (s (b i)) (c i) (s (b j)) (c j) (r w) ↔
        0 ≤ margin (z i) (y (ci i)) (z j) (y (ci j)) (y (ri w)) := by
      apply hm i j
      have step := (he i j w h).2.scale h2
      simp only [Function.comp_apply] at step
      convert step using 1
      simp only [margin, x, ci, ri, Sum.elim_inl, Sum.elim_inr, C, u]
      ring
    rw [crossing h, crossing (show z j < z i from hsl _ _ (um h)), left, right, left, right]
  simp only [J, Fintype.card_sum] at hQb hv
  refine ⟨Q, a, v ∘ ci, v ∘ li, v ∘ ri, hQ, hQb, ha,
    fun i => ⟨by exact_mod_cast (show (v (li i) : ℝ) < v (ri i) from width i), hv _, hv _⟩, ?_⟩
  intro i j
  rcases lt_trichotomy (s (b j)) (s (b i)) with h | h | h
  · exact cross i j h
  · have eu : u (b j) = u (b i) := by simp [u, h]
    have ec : c i = c j ↔ y (ci i) = y (ci j) := by
      have eq : x (ci i) = x (ci j) ↔ c i = c j := by
        change C i + Y = C j + Y ↔ _
        simp [C, eu, div_left_inj₀ h2.ne']
      rw [← eq]
      refine ⟨hxe _ _, fun hh => ?_⟩
      exact le_antisymm (le_of_not_gt fun h => (hxl _ _ h).ne hh.symm)
        (le_of_not_gt fun h => (hxl _ _ h).ne hh)
    exact (parallel h.symm (hlr i) (hlr j)).trans ((and_congr ec
      (and_congr (gap i j) (gap j i))).trans
        (parallel (show z i = z j from hse _ _ eu.symm) (width i) (width j)).symm)
  · exact meet_comm.trans ((cross j i h).trans meet_comm)

/-! ## The verifier

The certificate gives a common denominator, a list of `k` numerators and one record per
incident vertex. Each record gives the vertex, its slope numerator, intercept and two
abscissas. Cross multiplication uses only addition, multiplication and order on naturals.
-/

private abbrev Inst := KDirGraphRecognitionInstance
private abbrev Edge := ℕ × ℕ
private abbrev Row := ℕ × (ℕ × ℕ) × ℕ × ℕ
private abbrev Cert := ℕ × List ℕ × List Row

private def labels (E : List Edge) := E.flatMap fun e => [e.1, e.2]

private def linked (E : List Edge) (u v : ℕ) := (u, v) ∈ E ∨ (v, u) ∈ E

private def above (Q : ℕ) (u v : Row) (w : ℕ) :=
  Q * v.2.1.2 + v.2.1.1 * w ≤ Q * u.2.1.2 + u.2.1.1 * w

private def transverse (Q : ℕ) (u v : Row) :=
  v.2.1.1 < u.2.1.1 ∧ above Q v u u.2.2.1 ∧ above Q u v u.2.2.2 ∧
    above Q v u v.2.2.1 ∧ above Q u v v.2.2.2

private def hit (Q : ℕ) (u v : Row) :=
  (u.2.1.1 = v.2.1.1 ∧ u.2.1.2 = v.2.1.2 ∧ u.2.2.1 ≤ v.2.2.2 ∧ v.2.2.1 ≤ u.2.2.2) ∨
    transverse Q u v ∨ transverse Q v u

private def valid (k : ℕ) (i : Inst) (w : Cert) : Prop :=
  WellFormed i ∧ 0 < w.1 ∧ w.2.1.length = k ∧
  (w.2.2.map Prod.fst).Nodup ∧
  (∀ v ∈ labels i.2, ∃ u ∈ w.2.2, u.1 = v) ∧
  (∀ u ∈ w.2.2, u.1 ∈ labels i.2 ∧ u.2.1.1 ∈ w.2.1 ∧ u.2.2.1 < u.2.2.2) ∧
  ∀ u ∈ w.2.2, ∀ v ∈ w.2.2, u.1 ≠ v.1 → (linked i.2 u.1 v.1 ↔ hit w.1 u v)

private def slope (Q : ℕ) (u : Row) := (u.2.1.1 : ℝ) / Q

private theorem above_iff {Q : ℕ} (hQ : 0 < Q) (u v : Row) (w : ℕ) :
    above Q u v w ↔ 0 ≤ margin (slope Q u) u.2.1.2 (slope Q v) v.2.1.2 w := by
  have h : (0 : ℝ) < Q := by exact_mod_cast hQ
  unfold margin slope
  rw [← mul_le_mul_iff_right₀ h, mul_zero]
  have he : above Q u v w ↔ (Q : ℝ) * v.2.1.2 + v.2.1.1 * (w : ℝ) ≤
      (Q : ℝ) * u.2.1.2 + u.2.1.1 * (w : ℝ) := by unfold above; norm_cast
  rw [he]
  field_simp
  constructor <;> intro h' <;> linarith

private theorem hit_iff {Q : ℕ} (hQ : 0 < Q) {u v : Row}
    (hu : u.2.2.1 < u.2.2.2) (hv : v.2.2.1 < v.2.2.2) :
    hit Q u v ↔ meet (slope Q u) u.2.1.2 u.2.2.1 u.2.2.2
      (slope Q v) v.2.1.2 v.2.2.1 v.2.2.2 := by
  have h : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlt (i j : Row) (hij : i.2.1.1 < j.2.1.1) : slope Q i < slope Q j :=
    div_lt_div_of_pos_right (by exact_mod_cast hij) h
  unfold hit transverse
  rcases lt_trichotomy u.2.1.1 v.2.1.1 with e | e | e
  · rw [meet_comm, crossing (hlt u v e)]
    simp [e, e.ne, e.not_gt, above_iff hQ]
  · have he : slope Q u = slope Q v := by simp [slope, e]
    rw [parallel he (by exact_mod_cast hu) (by exact_mod_cast hv)]
    simp [e]
  · rw [crossing (hlt v u e)]
    simp [e, e.ne', e.not_gt, above_iff hQ]

private theorem adj_iff {i : Inst} {u v : Fin i.1} (h : u ≠ v) :
    (Graph i).Adj u v ↔ linked i.2 u.val v.val := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, h, linked]

private theorem incident {i : Inst} (h : WellFormed i) {v : ℕ} (hv : v ∈ labels i.2) :
    v < i.1 := by
  obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact (h.2 e he).1
  · exact (h.2 e he).2.1

private theorem linked_labels {E : List Edge} {u v : ℕ} (h : linked E u v) :
    u ∈ labels E ∧ v ∈ labels E := by
  rcases h with h | h
  · exact ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩
  · exact ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩

-- Reinsert isolated vertices on disjoint unit intervals after every recorded segment.
private theorem sound {k : ℕ} (hk : 2 ≤ k) {i : Inst} {w : Cert} (h : valid k i w) :
    WellFormed i ∧ KDirGraphRecognitionFeasible k i := by
  classical
  obtain ⟨Q, A, W⟩ := w
  obtain ⟨hw, hQ, hkA, -, hd, hv, hp⟩ := h
  dsimp only at hQ hkA hd hv hp
  subst k
  let B := W.toFinset.sup fun r => r.2.2.2
  have pick (u : Fin i.1) : ∃ r : Row, r.1 = u.val ∧ r.2.2.1 < r.2.2.2 ∧ r.2.1.1 ∈ A ∧
      (r ∈ W ∧ r.2.2.2 ≤ B ∨ u.val ∉ labels i.2 ∧ r.2.2.1 = B + 2 * u.val + 1 ∧
        r.2.2.2 = B + 2 * u.val + 2) := by
    by_cases hu : u.val ∈ labels i.2
    · obtain ⟨r, hr, he⟩ := hd _ hu
      exact ⟨r, he, (hv r hr).2.2, (hv r hr).2.1,
        Or.inl ⟨hr, Finset.le_sup (f := fun a : Row => a.2.2.2) (List.mem_toFinset.mpr hr)⟩⟩
    · let j : Fin A.length := ⟨0, by omega⟩
      exact ⟨(u.val, (A.get j, 0), B + 2 * u.val + 1, B + 2 * u.val + 2), rfl,
        Nat.lt_succ_self _, List.get_mem A j, Or.inr ⟨hu, rfl, rfl⟩⟩
  choose R he hl ha hc using pick
  choose b hb using fun u => List.mem_iff_get.mp (ha u)
  let s (j : Fin A.length) := (A.get j : ℝ) / Q
  let l (u) := ((R u).2.2.1 : ℝ)
  let r (u) := ((R u).2.2.2 : ℝ)
  let c (u) := ((R u).2.1.2 : ℝ)
  have hwidth (u) : l u < r u := Nat.cast_lt.mpr (hl u)
  refine ⟨hw, s, fun u => (l u, s (b u) * l u + c u), fun u => (r u, s (b u) * r u + c u),
    b, fun u => ⟨hwidth u, by dsimp; ring⟩, fun u v huv => ?_⟩
  rw [adj_iff huv, meet_iff (hwidth u) (hwidth v)]
  have hne : u.val ≠ v.val := mt Fin.ext huv
  have hs (j) : s (b j) = slope Q (R j) := by unfold s slope; rw [hb j]
  rcases hc u with ⟨hu, hbu⟩ | ⟨hu, hlu, hru⟩ <;>
    rcases hc v with ⟨hv, hbv⟩ | ⟨hv, hlv, hrv⟩
  · rw [hs, hs]
    have h := hp _ hu _ hv (by rwa [he, he])
    rw [he, he] at h
    exact h.trans (hit_iff hQ (hl u) (hl v))
  · refine iff_of_false (fun h => hv (linked_labels h).2) ?_
    rintro ⟨x, -, hx, hy, -⟩
    have : (R v).2.2.1 ≤ (R u).2.2.2 := (Nat.cast_le (α := ℝ)).mp (hy.trans hx)
    omega
  · refine iff_of_false (fun h => hu (linked_labels h).1) ?_
    rintro ⟨x, hx, -, -, hy, -⟩
    have : (R u).2.2.1 ≤ (R v).2.2.2 := (Nat.cast_le (α := ℝ)).mp (hx.trans hy)
    omega
  · refine iff_of_false (fun h => hu (linked_labels h).1) ?_
    rintro ⟨x, h1, h2, h3, h4, -⟩
    have hu' : (R u).2.2.1 ≤ (R v).2.2.2 := (Nat.cast_le (α := ℝ)).mp (h1.trans h4)
    have hv' : (R v).2.2.1 ≤ (R u).2.2.2 := (Nat.cast_le (α := ℝ)).mp (h3.trans h2)
    omega

private def small (k : ℕ) (i : Inst) (w : Cert) :=
  let H := 2 ^ drawingBits k w.2.2.length
  w.2.2.length ≤ 2 * i.2.length ∧ w.1 ≤ H ∧ (∀ j ∈ w.2.1, j ≤ H) ∧
    ∀ r ∈ w.2.2, r.1 < i.1 ∧ r.2.1.1 ≤ H ∧ r.2.1.2 ≤ H ∧ r.2.2.1 ≤ H ∧ r.2.2.2 ≤ H

private theorem complete {k : ℕ} (hk : 2 ≤ k) {i : Inst} (hw : WellFormed i)
    (hg : KDirGraphRecognitionFeasible k i) : ∃ w, valid k i w ∧ small k i w := by
  classical
  let _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let S := (labels i.2).toFinset
  let f (u : S) : Fin i.1 := ⟨u.val, incident hw (List.mem_toFinset.mp u.property)⟩
  obtain ⟨s, p, q, b, h, he⟩ := hg
  let l (u) := (p (f u)).1
  let r (u) := (q (f u)).1
  let c (u) := (p (f u)).2 - s (b (f u)) * l u
  have hl (u) : l u < r u := (h (f u)).1
  have hp (u) : p (f u) = (l u, s (b (f u)) * l u + c u) := by
    ext
    · rfl
    · dsimp [c]; ring
  have hq (u) : q (f u) = (r u, s (b (f u)) * r u + c u) := by
    ext
    · rfl
    · dsimp [c, r, l]
      linarith [(h (f u)).2]
  obtain ⟨Q, a, C, L, R, hQ, hQb, ha, hv, hh⟩ := short_drawing s (b ∘ f) c l r hl
  rw [Fintype.card_fin] at hQb hv
  let row (u : S) : Row := (u.val, (a (b (f u)), C u), L u, R u)
  let W := (univ : Finset S).toList.map row
  have hW : W.length = Fintype.card S := by simp [W]
  have hmem (u : S) : row u ∈ W := List.mem_map.mpr ⟨u, by simp, rfl⟩
  refine ⟨(Q, List.ofFn a, W), ⟨hw, hQ, List.length_ofFn, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change (W.map Prod.fst).Nodup
    unfold W
    rw [List.map_map]
    exact (Finset.nodup_toList _).map (show Function.Injective (Prod.fst ∘ row) from
      fun _ _ e => Subtype.ext e)
  · intro u hu
    exact ⟨_, hmem ⟨u, List.mem_toFinset.mpr hu⟩, rfl⟩
  · intro u hu
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu
    exact ⟨List.mem_toFinset.mp j.property, List.mem_ofFn.mpr ⟨_, rfl⟩, (hv j).1⟩
  · intro u hu v hv' hn
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu
    obtain ⟨k', -, rfl⟩ := List.mem_map.mp hv'
    have hne : f j ≠ f k' := fun e => hn (congrArg Fin.val e)
    have e := he _ _ hne
    rw [adj_iff hne, hp j, hq j, hp k', hq k', meet_iff (hl j) (hl k')] at e
    exact e.trans ((hh j k').trans (hit_iff hQ (u := row j) (v := row k')
      (hv j).1 (hv k').1).symm)
  · simp only [small, hW]
    refine ⟨?_, hQb, ?_, ?_⟩
    · have hlen (E : List Edge) : (labels E).length = 2 * E.length := by
        induction E with
        | nil => rfl
        | cons e E ih => simp [labels] at ih ⊢; omega
      rw [Fintype.card_coe, ← hlen]
      exact List.toFinset_card_le (labels i.2)
    · intro u hu
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
      exact (ha j).trans hQb
    · intro u hu
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu
      exact ⟨(f j).isLt, (ha _).trans hQb, (hv j).2.2,
        (hv j).1.le.trans (hv j).2.1, (hv j).2.1⟩

/-! ## Size on the framed binary encoding -/

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop PolyRaw
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)

-- The exponent `k` in the dimension bound is fixed before we choose this polynomial.
private def bitPoly (k : ℕ) : Polynomial ℕ :=
  let n := Polynomial.X + (Polynomial.X + Polynomial.X)
  let K := Polynomial.C k
  let m := n + n * (n * (n * (K * K)))
  let r := K + (K + K * K)
  let c := n * (n + (m + 4))
  let D := n * 2 + n * 2
  let d := 1 + D
  let h := n + (2 + (c + c))
  let e := (r + m) * d
  let f := (r + m) * h
  let N := (K * e + e + 1) ^ k
  let q := h + d + f + (N * (N + f + (e + 1) + 1) + 1)
  q + (c + c + q * D)

private theorem eval_bitPoly (k n : ℕ) : (bitPoly k).eval n = drawingBits k n := by
  simp [bitPoly, drawingBits, recordBits, witnessBits, gridBits, coordBits, detBits, coordDeg,
    precision, criticalBits, dimBound]

private def certPoly (k : ℕ) : Polynomial ℕ :=
  let m := (bitPoly k).comp (2 * Polynomial.X) + 1
  let row := 2 * (Polynomial.X + 1) + 1 + (2 * (2 * m + 1 + m) + 1 + (2 * m + 1 + m))
  2 * m + 1 + (2 * (Polynomial.C k * (2 * m + 1)) + 1 + 2 * Polynomial.X * (2 * row + 1))

private theorem short_encoding {k : ℕ} {x : List Bool} {i : Inst} {w : Cert}
    (hx : bitDecode x = some i) (hv : valid k i w) (hs : small k i w) :
    (bitEncode w).length ≤ (certPoly k).eval x.length := by
  obtain ⟨n, E⟩ := i
  obtain ⟨Q, A, W⟩ := w
  have hk : A.length = k := hv.2.2.1
  obtain ⟨hl, hQ, ha, hw⟩ := hs
  dsimp only at hl hQ ha hw
  have hlen := hl.trans (Nat.mul_le_mul_left 2 (decoded_snd_list_length_le hx))
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have he : decodeNat p = n := Option.some.inj hp
    rw [← he, List.length_append, length_delimit]
    exact (size_decodeNat_le p).trans (by omega)
  let m := (bitPoly k).eval (2 * x.length) + 1
  let B := 2 * (x.length + 1) + 1 + (2 * (2 * m + 1 + m) + 1 + (2 * m + 1 + m))
  have hsize {u : ℕ} (h : u ≤ 2 ^ drawingBits k W.length) : u.size ≤ m := by
    apply (Nat.size_le_size h).trans
    rw [Nat.size_pow, ← eval_bitPoly]
    exact Nat.add_le_add_right (TM2Composition.eval_mono (bitPoly k) hlen) 1
  have hA := list_nat_encode_length_le A m (fun u hu => hsize (ha u hu))
  rw [hk] at hA
  have hW : (bitEncode W).length ≤ 2 * x.length * (2 * B + 1) := by
    apply le_trans (length_encode_list_le W B ?_) (Nat.mul_le_mul_right _ hlen)
    rintro ⟨u, ⟨a, c⟩, l, r⟩ hu
    obtain ⟨hu, h1, h2, h3, h4⟩ := hw _ hu
    have h0 := (Nat.size_le_size hu.le).trans hn
    have hb := hsize h1
    have hc := hsize h2
    have hl := hsize h3
    have hr := hsize h4
    dsimp only at h0 hb hc hl hr
    simp only [encode_pair, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    unfold B
    omega
  have hq := hsize hQ
  simp only [encode_pair, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  simp only [certPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hA) _) hW)

/-! ## Polynomial time of the verifier

All list quantifiers scan a decoded list (or its indexed version), never a range cut off by
a binary vertex count. A universal check counts the failing entries.
-/

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Classical in
private def Fast (P : α → Prop) := PolyRaw (fun x => decide (P x))

namespace Fast

variable {P R : α → Prop} {f g : α → ℕ}

private theorem congr (hp : Fast P) (e : ∀ x, P x ↔ R x) : Fast R := by
  rwa [show R = P from funext fun x => propext (e x).symm]

private theorem and (hp : Fast P) (hr : Fast R) : Fast (fun x => P x ∧ R x) := by
  refine (PolyRaw.boolOp Bool.and hp hr).congr fun x => ?_
  by_cases h : P x <;> by_cases e : R x <;> simp [h, e]

private theorem or (hp : Fast P) (hr : Fast R) : Fast (fun x => P x ∨ R x) := by
  refine (PolyRaw.boolOp Bool.or hp hr).congr fun x => ?_
  by_cases h : P x <;> by_cases e : R x <;> simp [h, e]

private theorem not (hp : Fast P) : Fast (fun x => ¬ P x) := by
  refine (PolyRaw.ite hp (PolyRaw.const false) (PolyRaw.const true)).congr fun x => ?_
  by_cases h : P x <;> simp [h]

private theorem imp (hp : Fast P) (hr : Fast R) : Fast (fun x => P x → R x) :=
  (hp.not.or hr).congr fun _ => by tauto

private theorem iff (hp : Fast P) (hr : Fast R) : Fast (fun x => P x ↔ R x) :=
  ((hp.imp hr).and (hr.imp hp)).congr fun _ => iff_def.symm

private theorem eq (hf : PolyRaw f) (hg : PolyRaw g) : Fast (fun x => f x = g x) := by
  refine ((hf.pair hg).comp PolyRaw.natEq).congr fun x => ?_
  simp

private theorem lt (hf : PolyRaw f) (hg : PolyRaw g) : Fast (fun x => f x < g x) := by
  refine ((hf.pair hg).comp PolyRaw.natLt).congr fun x => ?_
  simp

private theorem le (hf : PolyRaw f) (hg : PolyRaw g) : Fast (fun x => f x ≤ g x) :=
  (lt hg hf).not.congr fun _ => not_lt

private theorem all {l : α → List β} {p : α → β → Prop} (hl : PolyRaw l)
    (hp : Fast fun a : α × β => p a.1 a.2) : Fast (fun x => ∀ b ∈ l x, p x b) := by
  classical
  let bad (x : α) (b : β) := if decide (p x b) then [] else [true]
  have h := PolyRaw.listFlatMap (f := bad) hl (PolyRaw.ite hp PolyRaw.nil (PolyRaw.const [true]))
  refine (eq (h.comp PolyRaw.length) (PolyRaw.const 0)).congr fun x => ?_
  rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  simp [bad]

private theorem ex {l : α → List β} {p : α → β → Prop} (hl : PolyRaw l)
    (hp : Fast fun a : α × β => p a.1 a.2) : Fast (fun x => ∃ b ∈ l x, p x b) := by
  refine (all (p := fun x b => ¬ p x b) hl hp.not).not.congr fun x => ?_
  simp

private theorem mem {l : α → List ℕ} (hf : PolyRaw f) (hl : PolyRaw l) :
    Fast (fun x => f x ∈ l x) :=
  (ex (p := fun x b => b = f x) hl (eq PolyRaw.snd (PolyRaw.fst.comp hf))).congr fun x => by simp

private theorem edge {E : α → List Edge} (hf : PolyRaw f) (hg : PolyRaw g) (he : PolyRaw E) :
    Fast (fun x => (f x, g x) ∈ E x) := by
  refine (ex (p := fun x e => e.1 = f x ∧ e.2 = g x) he
    ((eq (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp hf)).and
      (eq (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.fst.comp hg)))).congr fun x => ?_
  simp

private theorem nodup {l : α → List β} (hl : PolyRaw l)
    (he : ∀ {δ : Type} [BitstringEncoding δ] {u v : δ → β}, PolyRaw u → PolyRaw v →
      Fast fun x => u x = v x) : Fast (fun x => (l x).Nodup) := by
  have hz := hl.comp PolyRaw.zipIdx
  refine (all (p := fun x i => ∀ j ∈ (l x).zipIdx, i.1 = j.1 → i.2 = j.2) hz
    (all (p := fun (x : α × β × ℕ) j => x.2.1 = j.1 → x.2.2 = j.2)
      (PolyRaw.fst.comp hz) ((he (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst))
        (PolyRaw.snd.comp PolyRaw.fst)).imp (eq (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd))
          (PolyRaw.snd.comp PolyRaw.snd))))).congr fun x => ?_
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h i j hij
    exact Fin.ext (h ((l x)[i.val], i.val) (List.mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_getElem i.isLt)) ((l x)[j.val], j.val) (List.mem_zipIdx_iff_getElem?.mpr
        (List.getElem?_eq_getElem j.isLt)) hij)
  · intro h i hi j hj he
    obtain ⟨hi, ei⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hi)
    obtain ⟨hj, ej⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hj)
    exact congrArg Fin.val (h (a₁ := ⟨i.2, hi⟩) (a₂ := ⟨j.2, hj⟩)
      (ei.trans (he.trans ej.symm)))

end Fast

private theorem left {f : α → β × γ} (hf : PolyRaw f) : PolyRaw (fun x => (f x).1) :=
  hf.comp PolyRaw.fst

private theorem right {f : α → β × γ} (hf : PolyRaw f) : PolyRaw (fun x => (f x).2) :=
  hf.comp PolyRaw.snd

private theorem fast_above {Q w : α → ℕ} {u v : α → Row} (hq : PolyRaw Q) (hu : PolyRaw u)
    (hv : PolyRaw v) (hw : PolyRaw w) : Fast fun x => above (Q x) (u x) (v x) (w x) := by
  have price {r : α → Row} (hr : PolyRaw r) :=
    (hq.natMul (right (left (right hr)))).natAdd ((left (left (right hr))).natMul hw)
  exact Fast.le (price hv) (price hu)

private theorem fast_transverse {Q : α → ℕ} {u v : α → Row} (hq : PolyRaw Q) (hu : PolyRaw u)
    (hv : PolyRaw v) : Fast fun x => transverse (Q x) (u x) (v x) :=
  (Fast.lt (left (left (right hv))) (left (left (right hu)))).and
    ((fast_above hq hv hu (left (right (right hu)))).and
      ((fast_above hq hu hv (right (right (right hu)))).and
        ((fast_above hq hv hu (left (right (right hv)))).and
          (fast_above hq hu hv (right (right (right hv)))))))

private theorem fast_hit {Q : α → ℕ} {u v : α → Row} (hq : PolyRaw Q) (hu : PolyRaw u)
    (hv : PolyRaw v) : Fast fun x => hit (Q x) (u x) (v x) := by
  have hu₁ := left (right hu)
  have hv₁ := left (right hv)
  have hu₂ := right (right hu)
  have hv₂ := right (right hv)
  exact ((Fast.eq (left hu₁) (left hv₁)).and ((Fast.eq (right hu₁) (right hv₁)).and
    ((Fast.le (left hu₂) (right hv₂)).and (Fast.le (left hv₂) (right hu₂))))).or
    ((fast_transverse hq hu hv).or (fast_transverse hq hv hu))

private theorem raw_labels {E : α → List Edge} (he : PolyRaw E) :
    PolyRaw (fun x => labels (E x)) :=
  PolyRaw.listFlatMap (f := fun (_ : α) (e : Edge) => [e.1, e.2]) he
    ((left PolyRaw.snd).cons (right PolyRaw.snd).singleton)

private theorem fast_wellFormed : Fast (fun i : Inst => WellFormed i) := by
  apply Fast.and
  · apply Fast.nodup PolyRaw.snd
    intro δ _ u v hu hv
    exact ((Fast.eq (left hu) (left hv)).and (Fast.eq (right hu) (right hv))).congr
      fun x => Prod.ext_iff.symm
  · apply Fast.all PolyRaw.snd
    have he : PolyRaw (fun x : Inst × Edge => x.2) := PolyRaw.snd
    have hi : PolyRaw (fun x : Inst × Edge => x.1) := PolyRaw.fst
    exact (Fast.lt (left he) (left hi)).and ((Fast.lt (right he) (left hi)).and
      ((Fast.eq (left he) (right he)).not.and (Fast.edge (right he) (left he) (right hi)).not))

private theorem fast_valid (k : ℕ) : Fast fun x : Inst × Cert => valid k x.1 x.2 := by
  let D := Inst × Cert
  have hi : PolyRaw (fun x : D => x.1) := PolyRaw.fst
  have hw : PolyRaw (fun x : D => x.2) := PolyRaw.snd
  have hW := right (right hw)
  have hA := left (right hw)
  have he := right hi
  have hl := raw_labels he
  have hq := left hw
  unfold valid
  refine Fast.and (show Fast (fun x : D => WellFormed x.1) from
    hi.comp (show PolyRaw _ from fast_wellFormed)) ?_
  refine (Fast.lt (PolyRaw.const 0) hq).and ((Fast.eq (hA.comp PolyRaw.length)
    (PolyRaw.const k)).and ?_)
  refine Fast.and (Fast.nodup (PolyRaw.listMap (f := fun _ u => u.1) hW (left PolyRaw.snd))
    (fun hu hv => Fast.eq hu hv)) ?_
  refine Fast.and ?_ (Fast.and ?_ ?_)
  · apply Fast.all hl
    apply Fast.ex (PolyRaw.fst.comp hW)
    exact Fast.eq (left PolyRaw.snd) (right PolyRaw.fst)
  · apply Fast.all hW
    have hu : PolyRaw (fun x : D × Row => x.2) := PolyRaw.snd
    exact (Fast.mem (left hu) (PolyRaw.fst.comp hl)).and
      ((Fast.mem (left (left (right hu))) (PolyRaw.fst.comp hA)).and
        (Fast.lt (left (right (right hu))) (right (right (right hu)))))
  · apply Fast.all hW
    apply Fast.all (PolyRaw.fst.comp hW)
    have hd : PolyRaw (fun x : (D × Row) × Row => x.1.1) := left PolyRaw.fst
    have hu : PolyRaw (fun x : (D × Row) × Row => x.1.2) := right PolyRaw.fst
    have hv : PolyRaw (fun x : (D × Row) × Row => x.2) := PolyRaw.snd
    exact (Fast.eq (left hu) (left hv)).not.imp
      (((Fast.edge (left hu) (left hv) (hd.comp he)).or
        (Fast.edge (left hv) (left hu) (hd.comp he))).iff (fast_hit (hd.comp hq) hu hv))

private theorem instDec : PolyDecodable Inst :=
  polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))

private theorem certDec : PolyDecodable Cert := by
  have he := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  exact polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod he he))))

private theorem canonical : PolyCanonical Inst ∧ PolyCanonical Cert := by
  have he := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  exact ⟨polyCanonical_prod polyCanonical_nat (polyCanonical_list he),
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat (polyCanonical_prod he he))))⟩

/-- **k-DIR GRAPH RECOGNITION belongs to NP for every fixed `k ≥ 2`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem kDirGraphRecognition_mem_NP (k : ℕ) (hk : 2 ≤ k) :
    kDirGraphRecognitionDec k ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨⟨F, hF, eF⟩, ⟨G, hG, eG⟩⟩ := canonical
  obtain ⟨V, hV, eV⟩ := fast_valid k
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i : Inst => WellFormed i ∧ KDirGraphRecognitionFeasible k i)
    (check := fun i c => decide (valid k i c))
    (R := fun x w => (V (delimit (F x) ++ G w)).headD false)
    ?_ ?_ instDec certDec ?_ (certPoly k) ?_ ?_
  · intro x
    cases hx : bitDecode (α := Inst) x <;> simp [kDirGraphRecognitionDec, hx]
  · intro x w i c hx hw
    rw [eF _ _ hx, eG _ _ hw, ← encode_pair, eV, encode_bool]
    rfl
  · intro X W hX hW
    exact polyHead ((polyPack (hX.comp hF) (hW.comp hG)).comp hV)
  · intro i c h
    exact sound hk (of_decide_eq_true h)
  · rintro x i hx ⟨hw, hg⟩
    obtain ⟨w, hv, hs⟩ := complete hk hw hg
    exact ⟨w, decide_eq_true hv, short_encoding hx hv hs⟩

end

end MetaMathlibExt.Complexity.NPComplete.KDirGraphRecognition

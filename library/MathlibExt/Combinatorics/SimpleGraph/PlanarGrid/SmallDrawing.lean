/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.ChooseRows
public import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.Straighten
public import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# A polynomial bit bound for straight-line drawings

Start with a finite graph satisfying the closed-segment definition of
planarity. Complete it inside a frame, round the directed weights and
solve the averaging equations. The solution stays planar by the
no-fold and cut arguments. Cramer's rule clears both coordinate
denominators at once. A permutation expansion bounds the resulting
natural coordinates by an integer of quadratic bit length.
-/

@[expose] public noncomputable section

namespace SimpleGraph.PlanarGrid

open Set Filter Topology

open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn
open Finset Matrix

section Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For an integer matrix with entries of absolute value at most `m`,
the absolute determinant is at most `N! * m^N` in dimension `N`. -/
theorem determinant_bound (A : Matrix I I ℤ) (m : ℕ) (hm : ∀ i j, (A i j).natAbs ≤ m) :
    A.det.natAbs ≤ (Fintype.card I).factorial * m ^ Fintype.card I := by
  have prod (σ : Equiv.Perm I) (s : Finset I) :
      (∏ i ∈ s, A (σ i) i).natAbs ≤ m ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, Int.natAbs_mul, card_insert_of_notMem hi, pow_succ']
      exact Nat.mul_le_mul (hm _ _) ih
  rw [Matrix.det_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have term (σ : Equiv.Perm I) :
      (Equiv.Perm.sign σ • ∏ i, A (σ i) i).natAbs ≤ m ^ Fintype.card I := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simpa [h] using prod σ univ
  simpa [Fintype.card_perm] using
    (sum_le_card_nsmul univ _ (m ^ Fintype.card I) (fun σ _ => term σ))

private theorem cast_abs (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- For a nonsingular integer matrix and integer right hand side,
the absolute values of a real solution scaled by the absolute determinant
are the absolute integer Cramer numerators. -/
theorem integral_solution (A : Matrix I I ℤ) (b : I → ℤ) (x : I → ℝ)
    (hd : ((Int.castRingHom ℝ).mapMatrix A).det ≠ 0)
    (h : (Int.castRingHom ℝ).mapMatrix A *ᵥ x = (fun i => (b i : ℝ))) (i : I) :
    ((A.cramer b i).natAbs : ℝ) = A.det.natAbs * |x i| := by
  let T := Int.castRingHom ℝ
  let M := T.mapMatrix A
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd))
  have eq : M.cramer (T ∘ b) = M.det • x := by
    apply inj
    rw [mulVec_cramer, mulVec_smul, show M *ᵥ x = T ∘ b from h]
  have num : T (A.cramer b i) = M.det * x i := by
    rw [cramer_apply, T.map_det, RingHom.mapMatrix_apply, Matrix.map_updateCol]
    exact congrFun eq i
  rw [cast_abs, cast_abs, ← abs_mul]
  change |T (A.cramer b i)| = |T A.det * x i|
  rw [num, T.map_det]

end Matrix

/-- Number of bits allowed per coordinate in the small drawing of a graph
with `n` vertices, including the cost of three extra labels. -/
def bitBound (n : ℕ) : ℕ := 6 * (n+3)^2 + 2

private theorem size_bound {n k : ℕ} (hn : 3 ≤ n)
    (hk : k ≤ n.factorial * (n * (n ^ 3 + 1)) ^ n) : k.size ≤ 6 * n^2 + 2 := by
  have h : n^3 + 1 ≤ n^4 := by
    rw [pow_succ]
    have : 0 < n^3 := by positivity
    nlinarith
  rw [Nat.size_le]
  calc
    _ ≤ n.factorial * (n * (n^3 + 1)) ^ n := hk
    _ ≤ n^n * (n * n^4)^n := Nat.mul_le_mul (Nat.factorial_le_pow _)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _)
    _ = (n^6)^n := by rw [← mul_pow]; ring
    _ ≤ ((2^n)^6)^n := Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
    _ = 2^(6*n^2) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ < 2^(6*n^2+2) := by
      rw [pow_add]
      have : 0 < 2^(6*n^2) := by positivity
      omega

section Scaling

variable {V : Type*} [Fintype V] [DecidableEq V]
  {n : V → WithFrame V → ℕ} {q : WithFrame V → Point}

private def integral (n : V → WithFrame V → ℕ) :=
  system (fun v i => (n v i : ℤ)) Sum.inr

private theorem cast_system (n : V → WithFrame V → ℕ) :
    (Int.castRingHom ℝ).mapMatrix (integral n) = system (fun v i => (n v i : ℝ)) Sum.inr := by
  ext i j
  rcases i with v | i <;> simp [integral, system, RingHom.mapMatrix_apply, apply_ite]
  split <;> grind

private theorem entry_bound (hn : ∀ v i, n v i ≤ weightBound V) (a b : WithFrame V) :
    (integral n a b).natAbs ≤ Fintype.card (WithFrame V) * weightBound V := by
  have e : weightBound V ≤ Fintype.card (WithFrame V) * weightBound V :=
    Nat.le_mul_of_pos_left _ (by simp [WithFrame, Fintype.card_sum])
  rcases a with v | i
  · simp only [integral, system, of_apply]
    split
    · have h : ∑ j, n v j ≤ Fintype.card (WithFrame V) * weightBound V := by
        simpa using sum_le_card_nsmul univ (n v) (weightBound V) (fun j _ => hn v j)
      have he := (hn v b).trans e
      rw [← Nat.cast_sum]
      omega
    rw [sub_zero, Int.natAbs_natCast]
    exact (hn v b).trans e
  simp only [integral, system, of_apply]
  have hw : 0 < weightBound V := Nat.succ_pos _
  split
  · rw [Int.natAbs_one]; exact hw.trans_le e
  rw [Int.natAbs_zero]; exact Nat.zero_le _

private theorem rhs (c : Fin 3 → ℤ) (x : WithFrame V → ℝ)
    (h : Harmonic (fun v i => (n v i : ℝ)) x) (hc : ∀ i, x (.inr i) = c i) :
    (Int.castRingHom ℝ).mapMatrix (integral n) *ᵥ x =
      fun i => ((Sum.elim (fun _ => 0) c i : ℤ) : ℝ) := by
  rw [cast_system]
  funext i
  rcases i with v | i
  · rw [system_interior, h v]
    simp
  rw [system_eval, hc]
  rfl

private theorem coordinates (c : Fin 3 → ℤ) (x : WithFrame V → ℝ)
    (h : Harmonic (fun v i => (n v i : ℝ)) x) (hc : ∀ i, x (.inr i) = c i)
    (hd : ((Int.castRingHom ℝ).mapMatrix (integral n)).det ≠ 0)
    (hn : ∀ v i, n v i ≤ weightBound V) (hx : ∀ v, x (.inl v) ∈ Ioo (0 : ℝ) 1) :
    ∃ f : V → ℕ, ∀ v, (f v : ℝ) = (integral n).det.natAbs * x (.inl v) ∧
      (f v).size ≤ bitBound (Fintype.card V) := by
  let A := integral n
  let b := Sum.elim (fun _ : V => (0 : ℤ)) c
  let f (v) := (A.cramer b (.inl v)).natAbs
  refine ⟨f, fun v => ?_⟩
  have e : (f v : ℝ) = A.det.natAbs * x (.inl v) := by
    rw [← abs_of_pos (hx v).1]
    exact integral_solution A b x hd (rhs c x h hc) (.inl v)
  refine ⟨e, ?_⟩
  have he : (f v : ℝ) ≤ A.det.natAbs := by
    rw [e]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hx v).2.le
  have k : f v ≤ A.det.natAbs := by exact_mod_cast he
  have hb := k.trans (determinant_bound A _ (entry_bound hn))
  simp only [weightBound, WithFrame, Fintype.card_sum, Fintype.card_fin] at hb
  exact size_bound (by omega : 3 ≤ Fintype.card V + 3) hb

omit [DecidableEq V] in
private theorem scale (hr : Rigid (fun v i => (n v i : ℝ)))
    (hn : ∀ v i, n v i ≤ weightBound V)
    (hb : Balanced (fun v i => (n v i : ℝ)) q) (hq : Framed q) :
    ∃ (x y : V → ℕ) (s : ℝ), 0 < s ∧ ∀ v, ((x v : ℝ), (y v : ℝ)) = s • q (.inl v) ∧
      (x v).size ≤ bitBound (Fintype.card V) ∧ (y v).size ≤ bitBound (Fintype.card V) := by
  classical
  have hd := hr.det_ne Sum.inr Sum.inr_injective
  rw [← cast_system] at hd
  obtain ⟨x, hx⟩ := coordinates (fun i => if i = 1 then 1 else 0) _ hb.1
    (by intro i; fin_cases i <;> norm_num [hq.fixed, corner]) hd hn
    (fun v => ⟨(hq.inside v).1, by linarith [(hq.inside v).2.1, (hq.inside v).2.2]⟩)
  obtain ⟨y, hy⟩ := coordinates (fun i => if i = 2 then 1 else 0) _ hb.2
    (by intro i; fin_cases i <;> norm_num [hq.fixed, corner]) hd hn
    (fun v => ⟨(hq.inside v).2.1, by linarith [(hq.inside v).1, (hq.inside v).2.2]⟩)
  refine ⟨x, y, (integral n).det.natAbs, ?_, fun v =>
    ⟨Prod.ext (hx v).1 (hy v).1, (hx v).2, (hy v).2⟩⟩
  rw [cast_abs]
  rw [← RingHom.map_det] at hd
  exact abs_pos.mpr hd

end Scaling

variable {V : Type*} {G : SimpleGraph V} {p q : V → Point} {s : ℝ}

/-- A nonzero dilation preserves general position. -/
theorem General.dilate (h : General p) (hs : s ≠ 0) (he : ∀ v, q v = s • p v) :
    General q := by
  constructor
  · intro i j eq
    rw [he, he] at eq
    apply h.inj
    rw [← inv_smul_smul₀ hs (p i), eq, inv_smul_smul₀ hs]
  intro a b c ab ac bc
  rw [he, he, he, show turn (s • p a) (s • p b) (s • p c) =
    s^2 * turn (p a) (p b) (p c) by simp [turn]; ring]
  exact mul_ne_zero (pow_ne_zero _ hs) (h.pos ab ac bc)

/-- A nonzero dilation preserves separation of edges with disjoint endpoints. -/
theorem Separate.dilate (h : Separate p G) (hs : s ≠ 0) (he : ∀ v, q v = s • p v) :
    Separate q G := by
  have aux (a b : V) (t : ℝ) :
      s⁻¹ • mix (q a) (q b) t = mix (p a) (p b) t := by
    rw [he, he, mix, ray, ← smul_sub, smul_comm t s, ← smul_add, inv_smul_smul₀ hs]
    rfl
  intro a b c d hab hcd ac ad bc bd z hz hk
  obtain ⟨t, ht, e⟩ := segment_iff.mp hz
  obtain ⟨u, hu, f⟩ := segment_iff.mp hk
  exact h hab hcd ac ad bc bd (z := s⁻¹ • z)
    (segment_iff.mpr ⟨t, ht, e ▸ aux a b t⟩) (segment_iff.mpr ⟨u, hu, f ▸ aux c d u⟩)

/-- A finite straight-line planar graph has a crossing-free drawing in
general position with natural coordinates of at most `6 * (n+3)^2 + 2`
bits each, where `n` is the number of vertices. -/
theorem small_drawing [Fintype V] (h : G.IsPlanar) :
    ∃ x y : V → ℕ, (∀ v, (x v).size ≤ bitBound (Fintype.card V) ∧
        (y v).size ≤ bitBound (Fintype.card V)) ∧
      General (fun v => ((x v : ℝ), (y v : ℝ))) ∧
      Clear (fun v => ((x v : ℝ), (y v : ℝ))) G := by
  obtain ⟨p, H, hp, hs, sub⟩ := framed_completion h
  obtain ⟨w, hw, hb⟩ := hp.weights hs
  obtain ⟨n, hn, ha, hr⟩ := small_weights hw (hb.rigid hw hp hs)
  obtain ⟨q, hq, hg, hc⟩ := hr.placement
  have hf := hq.framed ha hp hs hg hc
  have hj := hp.straighten hs hf hg (hq.surround ha hp hs hg)
  obtain ⟨x, y, s, hpos, e⟩ := scale hr hn hq hf
  let r (i : V) := q (.inl i)
  have gen : General r :=
    ⟨hg.inj.comp Sum.inl_injective, fun _ _ _ ab ac bc =>
      hg.pos (Sum.inl_injective.ne ab) (Sum.inl_injective.ne ac) (Sum.inl_injective.ne bc)⟩
  have sep : Separate r G := fun _ _ _ _ ab cd ac ad bc bd =>
    hj.separate hg.inj (sub ab) (sub cd) (Sum.inl_injective.ne ac) (Sum.inl_injective.ne ad)
      (Sum.inl_injective.ne bc) (Sum.inl_injective.ne bd)
  have g := gen.dilate hpos.ne' (fun i => (e i).1)
  exact ⟨x, y, fun i => (e i).2, g, (sep.dilate hpos.ne' (fun i => (e i).1)).clear g⟩

section Signs

open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung (segment_comm segment_sep)

variable {a b c d : Point}

private theorem meet_line (h : turn a b c < 0) (k : 0 < turn a b d) :
    ∃ z ∈ Segment c d, turn a b z = 0 := by
  let u := turn a b c
  let v := turn a b d
  have ht : 0 < v - u := sub_pos.mpr (h.trans k)
  let t := -u / (v-u)
  have le : t ≤ 1 := (div_le_one ht).mpr (by unfold v u; linarith)
  refine ⟨mix c d t, segment_iff.mpr ⟨t, ⟨(div_pos (neg_pos.mpr h) ht).le, le⟩, rfl⟩, ?_⟩
  rw [turn_mix]
  change (1 - t)*u + t*v = 0
  have eq : t * (v-u) = -u := div_mul_cancel₀ _ ht.ne'
  linear_combination eq

private theorem straddle (h : turn a b c * turn a b d < 0) :
    ∃ z ∈ Segment c d, turn a b z = 0 := by
  rcases mul_neg_iff.mp h with k | k
  · obtain ⟨z, hz, e⟩ := meet_line k.2 k.1
    exact ⟨z, (segment_comm _ _).subset hz, e⟩
  exact meet_line k.1 k.2

private theorem lines_unique (h : turn a b c * turn a b d < 0) {x y : Point}
    (i : turn a b x = 0) (j : turn a b y = 0) (k : turn c d x = 0)
    (l : turn c d y = 0) : x = y := by
  have he : turn a b d - turn a b c ≠ 0 := sub_ne_zero.mpr fun e => by
    rw [e] at h
    exact h.not_ge (mul_self_nonneg _)
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left he
    unfold turn at *
    linear_combination (d.1-c.1)*(i-j) - (b.1-a.1)*(k-l)
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left he
  unfold turn at *
  linear_combination (d.2-c.2)*(i-j) - (b.2-a.2)*(k-l)

/-- When no endpoint lies on the supporting line of the other segment,
the closed segments are disjoint exactly when one line has the other two
endpoints strictly on the same side. The sufficient direction uses
`Jung.segment_sep`. -/
theorem disjoint_iff (ac : turn a b c ≠ 0) (ad : turn a b d ≠ 0)
    (ca : turn c d a ≠ 0) (cb : turn c d b ≠ 0) :
    (∀ ⦃z⦄, z ∈ Segment a b → z ∉ Segment c d) ↔
      0 < turn a b c * turn a b d ∨ 0 < turn c d a * turn c d b := by
  constructor
  · intro hn
    by_contra! h
    have i := h.1.lt_of_ne (mul_ne_zero ac ad)
    have j := h.2.lt_of_ne (mul_ne_zero ca cb)
    obtain ⟨x, hx, he⟩ := straddle i
    obtain ⟨y, hy, hf⟩ := straddle j
    exact hn hy (lines_unique i he (turn_zero hy) (turn_zero hx) hf ▸ hx)
  rintro (h | h) z hz he
  · exact segment_sep a b c d h ⟨hz, he⟩
  exact segment_sep c d a b h ⟨he, hz⟩

end Signs

end SimpleGraph.PlanarGrid

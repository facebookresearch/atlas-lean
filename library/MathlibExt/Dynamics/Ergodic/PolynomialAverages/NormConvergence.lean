/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.PolynomialAverages.MeanSystem
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Norm convergence of polynomial averages in finitely additive systems

For a `MeanSystem` of an abelian group `G`, polynomial sequences `g i : ℕ → G` and functions `f i`
of the algebra of the system, indexed by a finite type, the averages over `n < K` of
`x ↦ ∏ i, f i (g i n • x)` are Cauchy for the seminorm `f ↦ (mean (f ^ 2)) ^ (1 / 2)`
(`normConverges_of_isPolySeq`).
-/

@[expose] public section

namespace MathlibExt.Dynamics.PolynomialAverages

open Filter Topology Finset
open scoped InnerProductSpace

universe u

/-- A family `Q` of sequences has the convergence property if, in every system and for all finite
families of sequences of `Q` and of functions in the algebra of the system, the averages of the
products are Cauchy in mean square. -/
def NormConverges : FamilyProp := fun G _ Q =>
  ∀ (Ω : Type u) (S : MeanSystem G Ω) (ι : Type) [Fintype ι] (g : ι → ℕ → G) (f : ι → Ω → ℝ),
    (∀ i, g i ∈ Q) → (∀ i, f i ∈ S.alg) → ∀ ε > 0, ∃ K₀, ∀ K ≥ K₀, ∀ K' ≥ K₀,
      S.mean (fun x => (S.avg g f K x - S.avg g f K' x) ^ 2) ≤ ε

private lemma NormConverges.mono {G : Type} [AddCommGroup G] {Q Q' : Set (ℕ → G)} (h : Q ⊆ Q')
    (hQ' : NormConverges.{u} G Q') : NormConverges.{u} G Q :=
  fun Ω S ι _ g f hg hf => hQ' Ω S ι g f (fun i => h (hg i)) hf

private lemma NormConverges.of_const {G : Type} [AddCommGroup G] {Q : Set (ℕ → G)}
    (h : ∀ q ∈ Q, IsPolySeq 0 q) : NormConverges.{u} G Q := by
  intro Ω S ι _ g f hg hf ε hε
  have key : ∀ K : ℕ, 1 ≤ K → S.avg g f K = fun x => ∏ i, f i (S.act (g i 0) x) := by
    intro K hK
    have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.1 hK
    funext x
    have : ∀ n ∈ range K, ∏ i, f i (S.act (g i n) x) = ∏ i, f i (S.act (g i 0) x) := by
      intro n _
      exact prod_congr rfl fun i _ => by rw [h _ (hg i) n]
    rw [MeanSystem.avg, sum_congr rfl this, sum_const, card_range, nsmul_eq_mul,
      inv_mul_cancel_left₀ hK']
  refine ⟨1, fun K hK K' hK' => ?_⟩
  rw [key K hK, key K' hK']
  have : (fun x : Ω => (∏ i, f i (S.act (g i 0) x) - ∏ i, f i (S.act (g i 0) x)) ^ 2) = 0 := by
    funext x; simp
  rw [this, S.mean_zero]
  exact hε.le

/-- The square of an average is at most the average of the squares. -/
private lemma sq_avg_le (N : ℕ) (c : ℕ → ℝ) :
    ((N : ℝ)⁻¹ * ∑ m ∈ range N, c m) ^ 2 ≤ (N : ℝ)⁻¹ * ∑ m ∈ range N, c m ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := sq_sum_le_card_mul_sum_sq (s := range N) (f := c)
  rw [card_range] at h
  calc ((N : ℝ)⁻¹ * ∑ m ∈ range N, c m) ^ 2
      = ((N : ℝ)⁻¹) ^ 2 * (∑ m ∈ range N, c m) ^ 2 := by ring
    _ ≤ ((N : ℝ)⁻¹) ^ 2 * (N * ∑ m ∈ range N, c m ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

/-- Shifting by `n` a sum of consecutive terms of a sequence bounded by `V` changes it by at most
`2 n V`. -/
private lemma abs_sum_shift_sub_le {c : ℕ → ℝ} {V : ℝ} (hV : ∀ m, |c m| ≤ V) (N n : ℕ) :
    |∑ m ∈ range N, c (n + m) - ∑ m ∈ range N, c m| ≤ 2 * n * V := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ m ∈ range N, c (n + 1 + m) - ∑ m ∈ range N, c (n + m) = c (n + N) - c n := by
      rw [← sum_sub_distrib]
      have := sum_range_sub (fun m => c (n + m)) N
      simp only [add_zero] at this
      rw [← this]
      exact sum_congr rfl fun m _ => by rw [show n + 1 + m = n + (m + 1) by ring]
    have h2 : |c (n + N) - c n| ≤ 2 * V := by
      have h3 := abs_sub (c (n + N)) (c n)
      have := hV (n + N)
      have := hV n
      linarith
    have h3 : ∑ m ∈ range N, c (n + 1 + m) - ∑ m ∈ range N, c m =
        (c (n + N) - c n) + (∑ m ∈ range N, c (n + m) - ∑ m ∈ range N, c m) := by
      rw [← h1]; ring
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

/-- The convergence property passes from the reduction of a family at a nonconstant sequence to
the family. -/
lemma NormConverges.of_reduce {G : Type} [AddCommGroup G] {Q : Set (ℕ → G)} {r : ℕ → G}
    (h0 : 0 ∈ Q) (hr : ¬ IsPolySeq 0 r) (hred : NormConverges.{u} (ℕ → G) (reduce r Q)) :
    NormConverges.{u} G Q := by
  classical
  intro Ω S ι _ g f hg hf
  -- separate the indices whose sequence differs from `r` by a constant
  let p : ι → Prop := fun i => IsPolySeq 0 (g i - r)
  let w : ℕ → Ω → ℝ := fun n x => ∏ i : {i // ¬ p i}, f i (S.act (g i n) x)
  let F : Ω → ℝ := fun x => ∏ i : {i // p i}, f i (S.act (g i 0 - r 0) x)
  have hw : ∀ n, w n ∈ S.alg := fun n =>
    S.prod_mem (f := fun i : {i // ¬ p i} => f i) (fun i => hf i) fun i => g i n
  have hF : F ∈ S.alg :=
    S.prod_mem (f := fun i : {i // p i} => f i) (fun i => hf i) fun i => g i 0 - r 0
  have hprod : ∀ n x, ∏ i, f i (S.act (g i n) x) = w n x * F (S.act (r n) x) := by
    intro n x
    rw [← Fintype.prod_subtype_mul_prod_subtype p, mul_comm]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    have h1 : g i n - r n = g i 0 - r 0 := i.2 n
    rw [← S.act_add, ← h1, sub_add_cancel]
  -- a uniform bound for the weights
  obtain ⟨W, hW0, hW⟩ : ∃ W, 0 ≤ W ∧ ∀ n x, |w n x| ≤ W := by
    choose C hC using fun i => S.bounded (f i) (hf i)
    refine ⟨∏ i : {i // ¬ p i}, |C i|, prod_nonneg fun i _ => abs_nonneg _, fun n x => ?_⟩
    rw [abs_prod]
    exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => (hC i _).trans (le_abs_self _)
  -- the operators
  let Φ : ℕ → S.Pre →ₗ[ℝ] S.Pre := fun n =>
    { toFun := fun v => S.toPre (fun x => w n x * S.val v (S.act (r n) x))
        (S.alg.mul_mem (hw n) (S.comp_mem _ (S.val_mem v) (r n)))
      map_add' := fun v v' => by
        refine Subtype.ext (funext fun x => ?_)
        change w n x * S.val (v + v') _ = w n x * S.val v _ + w n x * S.val v' _
        rw [map_add, Pi.add_apply, mul_add]
      map_smul' := fun c v => by
        refine Subtype.ext (funext fun x => ?_)
        change w n x * S.val (c • v) _ = c * (w n x * S.val v _)
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        ring }
  let Ψ : ℕ → S.Pre → S.Pre := fun n v =>
    S.toPre (fun x => w n (S.act (-r n) x) * S.val v (S.act (-r n) x))
      (S.comp_mem _ (S.alg.mul_mem (hw n) (S.val_mem v)) (-r n))
  have hΦval : ∀ n v x, S.val (Φ n v) x = w n x * S.val v (S.act (r n) x) := fun _ _ _ => rfl
  have hΨval : ∀ n v x, S.val (Ψ n v) x =
      w n (S.act (-r n) x) * S.val v (S.act (-r n) x) := fun _ _ _ => rfl
  have hΦnorm : ∀ n v, ‖Φ n v‖ ≤ W * ‖v‖ := by
    intro n v
    refine le_of_sq_le_sq ?_ (mul_nonneg hW0 (norm_nonneg _))
    rw [mul_pow, S.norm_sq, S.norm_sq, ← S.mean_comp _ (S.alg.mul_mem (S.val_mem v) (S.val_mem v))
      (r n), ← S.mean_smul _ _ (S.comp_mem _ (S.alg.mul_mem (S.val_mem v) (S.val_mem v)) (r n))]
    refine S.mean_mono (S.alg.mul_mem (S.val_mem _) (S.val_mem _)) (S.alg.smul_mem
      (S.comp_mem _ (S.alg.mul_mem (S.val_mem v) (S.val_mem v)) (r n)) _) fun x => ?_
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hΦval]
    have h1 : w n x ^ 2 ≤ W ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hW n x) 2
    calc _ = w n x ^ 2 * (S.val v (S.act (r n) x) * S.val v (S.act (r n) x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (mul_self_nonneg _)
  have hΦΨ : ∀ n v v', ⟪Φ n v, v'⟫_ℝ = ⟪v, Ψ n v'⟫_ℝ := by
    intro n v v'
    rw [S.inner_def, S.inner_def, ← S.mean_comp _ (S.alg.mul_mem (S.val_mem v)
      (S.val_mem (Ψ n v'))) (r n)]
    congr 1
    funext x
    simp only [Pi.mul_apply, hΦval, hΨval, ← S.act_add, neg_add_cancel, S.act_zero]
    ring
  let A : ℕ → S.Pre →ₗ[ℝ] S.Pre := fun K => (K : ℝ)⁻¹ • ∑ n ∈ range K, Φ n
  let B : ℕ → S.Pre → S.Pre := fun K v => (K : ℝ)⁻¹ • ∑ n ∈ range K, Ψ n v
  have hAval : ∀ K v x, S.val (A K v) x =
      (K : ℝ)⁻¹ * ∑ n ∈ range K, w n x * S.val v (S.act (r n) x) := by
    intro K v x
    simp only [A, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, hΦval]
  have hBval : ∀ K v x, S.val (B K v) x =
      (K : ℝ)⁻¹ * ∑ n ∈ range K, w n (S.act (-r n) x) * S.val v (S.act (-r n) x) := by
    intro K v x
    simp only [B, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hΨval]
  have hAnorm : ∀ K v, ‖A K v‖ ≤ W * ‖v‖ := by
    intro K v
    have h0' : 0 ≤ W * ‖v‖ := mul_nonneg hW0 (norm_nonneg _)
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simpa [A] using h0'
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    simp only [A, LinearMap.smul_apply, LinearMap.sum_apply]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hK'.le), inv_mul_le_iff₀ hK']
    calc ‖∑ n ∈ range K, Φ n v‖ ≤ ∑ n ∈ range K, ‖Φ n v‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ range K, W * ‖v‖ := sum_le_sum fun n _ => hΦnorm n v
      _ = _ := by simp
  have hAB : ∀ K v v', ⟪A K v, v'⟫_ℝ = ⟪v, B K v'⟫_ℝ := by
    intro K v v'
    simp only [A, B, LinearMap.smul_apply, LinearMap.sum_apply, real_inner_smul_left,
      real_inner_smul_right, sum_inner, inner_sum, hΦΨ]
  -- the averages are the images of `F` under the operators
  have havg : ∀ K, S.avg g f K = S.val (A K (S.toPre F hF)) := by
    intro K
    funext x
    rw [hAval, MeanSystem.avg]
    simp only [hprod, S.val_toPre]
  suffices hC : CauchySeq fun K => A K (S.toPre F hF) by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hC
    obtain ⟨K₀, hK₀⟩ := hC (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    refine ⟨K₀, fun K hK K' hK' => ?_⟩
    have h1 := hK₀ K hK K' hK'
    rw [dist_eq_norm] at h1
    have h2 : ‖A K (S.toPre F hF) - A K' (S.toPre F hF)‖ ^ 2 ≤ ε := by
      calc _ ≤ Real.sqrt ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
        _ = ε := Real.sq_sqrt hε.le
    rw [S.norm_sq] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 1
    funext x
    rw [havg, havg, Pi.mul_apply, map_sub, Pi.sub_apply, sq]
  refine cauchySeq_of_formal_adjoint_comp_stable hAnorm hAB ?_ _
  intro v U hU ε hε
  -- bounds
  obtain ⟨V, hV⟩ := S.bounded _ (S.val_mem v)
  set V' : ℝ := W * |V| with hV'def
  have hV'0 : 0 ≤ V' := mul_nonneg hW0 (abs_nonneg _)
  have havg_le : ∀ (N : ℕ) (c : ℕ → ℝ) (L : ℝ), 0 ≤ L → (∀ n ∈ range N, |c n| ≤ L) →
      |(N : ℝ)⁻¹ * ∑ n ∈ range N, c n| ≤ L := by
    intro N c L hL hc
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using hL
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hN'.le), inv_mul_le_iff₀ hN']
    calc |∑ n ∈ range N, c n| ≤ ∑ n ∈ range N, |c n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ range N, L := sum_le_sum hc
      _ = _ := by simp
  have hvb : ∀ N x, |S.val (A N v) x| ≤ V' := by
    intro N x
    rw [hAval]
    refine havg_le _ _ _ hV'0 fun n _ => ?_
    rw [abs_mul]
    exact mul_le_mul (hW n x) ((hV _).trans (le_abs_self V)) (abs_nonneg _) hW0
  -- the reduced family on the ultraproduct system
  let S' := S.ultra U
  let g' : {i // ¬ p i} ⊕ {i // ¬ p i} ⊕ Unit → ℕ → ℕ → G :=
    Sum.elim (fun i => liftSeq (g i)) (Sum.elim (fun i => shiftSeq (g i - r) + liftSeq r)
      fun _ => shiftSeq (0 - r) + liftSeq r)
  let f' : {i // ¬ p i} ⊕ {i // ¬ p i} ⊕ Unit → ℕ × ℕ × Ω → ℝ :=
    Sum.elim (fun i y => f i y.2.2) (Sum.elim (fun i y => f i y.2.2)
      fun _ y => S.val (A y.1 v) y.2.2)
  have hg' : ∀ i, g' i ∈ reduce r Q := by
    rintro (i | i | i)
    · exact ⟨g i, hg i, i.2, Or.inl rfl⟩
    · exact ⟨g i, hg i, i.2, Or.inr rfl⟩
    · refine ⟨0, h0, fun h => hr ?_, Or.inr rfl⟩
      simpa using h.neg
  have hf' : ∀ i, f' i ∈ S'.alg := by
    rintro (i | i | i)
    · exact ⟨fun _ _ => hf i, (S.bounded _ (hf i)).imp fun C hC y => hC _⟩
    · exact ⟨fun _ _ => hf i, (S.bounded _ (hf i)).imp fun C hC y => hC _⟩
    · exact ⟨fun N _ => S.val_mem (A N v), V', fun y => hvb _ _⟩
  obtain ⟨K₀, hK₀⟩ := hred _ S' _ g' f' hg' hf' (ε ^ 2 / 8) (by positivity)
  refine ⟨K₀, fun K hK K' hK' => ?_⟩
  have hmean := hK₀ K hK K' hK'
  let c : ℕ → ℕ → Ω → ℝ := fun N j z => w j (S.act (-r j) z) * S.val (A N v) (S.act (-r j) z)
  have hL0 : 0 ≤ W * V' := mul_nonneg hW0 hV'0
  have hc : ∀ N j z, |c N j z| ≤ W * V' := fun N j z => by
    rw [abs_mul]
    exact mul_le_mul (hW _ _) (hvb _ _) (abs_nonneg _) hW0
  have havg' : ∀ (J N m : ℕ) (x : Ω), S'.avg g' f' J (N, m, x) =
      (J : ℝ)⁻¹ * ∑ n ∈ range J, w n x * c N (n + m) (S.act (r n) x) := by
    intro J N m x
    rw [MeanSystem.avg]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    have e0 : ∀ φ : Unit → ℝ, ∏ a, φ a = φ () := fun φ => by simp
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, e0]
    have e1 : ∀ a : G, S.act (a - r (n + m) + r n) x =
        S.act a (S.act (-r (n + m)) (S.act (r n) x)) := by
      intro a
      rw [← S.act_add, ← S.act_add]
      congr 1
      abel
    change w n x * ((∏ i : {i // ¬ p i}, f i (S.act (g i (n + m) - r (n + m) + r n) x)) *
      S.val (A N v) (S.act (0 - r (n + m) + r n) x)) = _
    simp only [e1, S.act_zero]
    rfl
  -- comparison of the images under the operators with the averages on the ultraproduct system
  have hcomp : ∀ (J N : ℕ) (x : Ω), |S.val (A J (B N (A N v))) x -
      (N : ℝ)⁻¹ * ∑ m ∈ range N, S'.avg g' f' J (N, m, x)| ≤
      W * ((N : ℝ)⁻¹ * (2 * J * (W * V'))) := by
    intro J N x
    have h1 : S.val (A J (B N (A N v))) x = (J : ℝ)⁻¹ * ∑ n ∈ range J,
        w n x * ((N : ℝ)⁻¹ * ∑ m ∈ range N, c N m (S.act (r n) x)) := by
      rw [hAval]
      simp only [hBval, c]
    have h2 : (N : ℝ)⁻¹ * ∑ m ∈ range N, S'.avg g' f' J (N, m, x) = (J : ℝ)⁻¹ * ∑ n ∈ range J,
        w n x * ((N : ℝ)⁻¹ * ∑ m ∈ range N, c N (n + m) (S.act (r n) x)) := by
      simp only [havg', mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by ring
    rw [h1, h2, ← mul_sub, ← sum_sub_distrib]
    refine havg_le _ _ _ (by positivity) fun n hn => ?_
    have hNinv : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg N)
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hNinv]
    have h3 := abs_sum_shift_sub_le (c := fun m => c N m (S.act (r n) x))
      (fun m => hc N m _) N n
    rw [abs_sub_comm] at h3
    have h4 : (n : ℝ) ≤ J := by exact_mod_cast (mem_range.1 hn).le
    refine mul_le_mul (hW n x) (mul_le_mul_of_nonneg_left (h3.trans ?_) hNinv) (by positivity) hW0
    exact mul_le_mul_of_nonneg_right (by linarith) hL0
  -- the error term
  let η : ℕ → ℝ := fun N => W * ((N : ℝ)⁻¹ * (2 * K * (W * V'))) +
    W * ((N : ℝ)⁻¹ * (2 * K' * (W * V')))
  have hη : Tendsto (fun N => 2 * η N ^ 2 * S.mean 1) atTop (𝓝 0) := by
    have h1 : Tendsto η atTop (𝓝 0) := by
      have h2 : ∀ a : ℝ, Tendsto (fun N : ℕ => W * ((N : ℝ)⁻¹ * a)) atTop (𝓝 0) := by
        intro a
        have := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const a).const_mul W
        simpa using this
      simpa using (h2 _).add (h2 _)
    have := ((h1.pow 2).const_mul 2).mul_const (S.mean 1)
    simpa using this
  let D : ℕ × ℕ × Ω → ℝ := fun y => (S'.avg g' f' K y - S'.avg g' f' K' y) ^ 2
  have hD : D ∈ S.ultraAlg :=
    S.ultraAlg.pow_mem (S.ultraAlg.sub_mem (S'.avg_mem hf' K) (S'.avg_mem hf' K')) 2
  have hlim := S.tendsto_fibreMean U hD
  have hev1 : ∀ᶠ N in (U : Filter ℕ), S.fibreMean D N < ε ^ 2 / 4 :=
    hlim.eventually_lt_const (lt_of_le_of_lt hmean (by
      have : 0 < ε ^ 2 := by positivity
      linarith))
  have hev2 : ∀ᶠ N in (U : Filter ℕ), 2 * η N ^ 2 * S.mean 1 < ε ^ 2 / 2 :=
    (hη.mono_left hU).eventually_lt_const (by positivity)
  filter_upwards [hev1, hev2] with N hN1 hN2
  refine le_of_sq_le_sq ?_ hε.le
  rw [S.norm_sq]
  have hDN : ∀ m ∈ range N, (fun x => D (N, m, x)) ∈ S.alg := fun m _ => hD.1 N m
  have hbound : S.mean (S.val (A K (B N (A N v)) - A K' (B N (A N v))) *
      S.val (A K (B N (A N v)) - A K' (B N (A N v)))) ≤
      S.mean ((2 : ℝ) • ((N : ℝ)⁻¹ • ∑ m ∈ range N, fun x => D (N, m, x)) +
        fun _ => 2 * η N ^ 2) := by
    refine S.mean_mono (S.alg.mul_mem (S.val_mem _) (S.val_mem _))
      (S.alg.add_mem (S.alg.smul_mem (S.alg.smul_mem (S.alg.sum_mem hDN) _) _) (S.const_mem _))
      fun x => ?_
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_sub,
      Pi.sub_apply]
    have h1 := hcomp K N x
    have h2 := hcomp K' N x
    have h3 := sq_avg_le N fun m => S'.avg g' f' K (N, m, x) - S'.avg g' f' K' (N, m, x)
    rw [sum_sub_distrib, mul_sub] at h3
    set a := S.val (A K (B N (A N v))) x
    set a' := S.val (A K' (B N (A N v))) x
    set b := (N : ℝ)⁻¹ * ∑ m ∈ range N, S'.avg g' f' K (N, m, x)
    set b' := (N : ℝ)⁻¹ * ∑ m ∈ range N, S'.avg g' f' K' (N, m, x)
    have h4 : |(a - a') - (b - b')| ≤ η N := by
      have h5 : (a - a') - (b - b') = (a - b) - (a' - b') := by ring
      rw [h5]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have h6 : ((a - a') - (b - b')) ^ 2 ≤ η N ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h4 2
    have h7 : (a - a') * (a - a') ≤ 2 * (b - b') ^ 2 + 2 * ((a - a') - (b - b')) ^ 2 := by
      nlinarith [sq_nonneg ((b - b') - ((a - a') - (b - b')))]
    calc (a - a') * (a - a') ≤ 2 * (b - b') ^ 2 + 2 * ((a - a') - (b - b')) ^ 2 := h7
      _ ≤ 2 * ((N : ℝ)⁻¹ * ∑ m ∈ range N, D (N, m, x)) + 2 * η N ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left h3 zero_le_two)
          (mul_le_mul_of_nonneg_left h6 zero_le_two)
  refine hbound.trans ?_
  rw [S.mean_add _ (S.alg.smul_mem (S.alg.smul_mem (S.alg.sum_mem hDN) _) _) _ (S.const_mem _),
    S.mean_smul _ _ (S.alg.smul_mem (S.alg.sum_mem hDN) _), S.mean_smul _ _ (S.alg.sum_mem hDN),
    S.mean_sum _ hDN, S.mean_const]
  change 2 * S.fibreMean D N + 2 * η N ^ 2 * S.mean 1 ≤ ε ^ 2
  linarith

/-- **Norm convergence of polynomial averages.** Every finite family of polynomial sequences in an
abelian group has the convergence property. -/
theorem normConverges_of_isPolySeq (e : ℕ) (G : Type) [AddCommGroup G] (Q : Set (ℕ → G))
    (hQ : Q.Finite) (h : ∀ q ∈ Q, IsPolySeq e q) : NormConverges.{u} G Q :=
  isPolySeq_family_induction (P := NormConverges.{u})
    (fun _ _ _ _ hsub hQ' => NormConverges.mono hsub hQ') (fun _ _ _ => NormConverges.of_const)
    (fun _ _ _ _ h0 hr => NormConverges.of_reduce h0 hr) e G Q hQ h

end MathlibExt.Dynamics.PolynomialAverages

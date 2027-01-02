/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Analysis.ShareOfLargestPowers

/-!
# Error feedback: compressed steps stay within a bounded distance of their virtual iterate

In data-parallel training each worker sends a compressed gradient, for instance only its $k$ largest
coordinates. With error feedback the worker keeps what the compression dropped,
$e_{t+1} = e_t + g_t - C(e_t + g_t)$, adds it to the next gradient, and steps by
$x_{t+1} = x_t - \eta C(e_t + g_t)$, starting from $e_0 = 0$. Whatever the compressor and the
gradients, the virtual iterate $x_t - \eta e_t$ moves by exactly $-\eta g_t$. The gradient $g_t$ is
taken at $x_t$, not at the virtual iterate, so the virtual iterate is not a plain SGD path; but when
the compressor keeps a share $\delta \in (0, 1]$ of the squared norm and the gradients have norm at
most $G$, the error is at most $\sqrt{1-\delta}/(1 - \sqrt{1-\delta}) \, G$ at every step, so $x_t$
stays within $|\eta|$ times that distance of the virtual iterate. The top-$k$ compressor, which
keeps for every vector $k$ of its $d$ coordinates of largest absolute value, keeps at least the
share $k/d$ for $1 \le k \le d$, and so stays within that distance with $\delta = k/d$.

* `keep`, `norm_sub_keep_sq`: keeping a set of $k$ coordinates of largest absolute value,
  `MathlibExt.IsTopSet` for the weights $|v_i|$, loses at most the share $1 - k/d$ of the squared
  norm.
* `topSet`, `topSet_spec`, `topK`, `norm_topK_sub_sq`: the top-$k$ compressor, with a fixed choice
  of such a set for every vector, and its share.
* `efState`: the iterates and errors of compressed steps with error feedback.
* `virtual_step`: the virtual iterate moves by $-\eta g_t$, whatever the compressor and the
  gradients.
* `norm_error_le`: for $\delta \in (0, 1]$ and gradients of norm at most $G$, the bound on the error
  and on the distance to the virtual iterate, at every step.
* `norm_error_topK_le`: the bound on the error for the top-$k$ compressor, $1 \le k \le d$.

**Reading.** Keeping one of $d = 4$ coordinates gives $\delta = 1/4$ and the bound
$(3 + 2\sqrt{3}) \, G$ on the error (tests).

## References

* F. Seide, H. Fu, J. Droppo, G. Li and D. Yu, *1-Bit Stochastic Gradient Descent and its
  Application to Data-Parallel Distributed Training of Speech DNNs*, Interspeech, 2014.
* S. U. Stich, J.-B. Cordonnier and M. Jaggi, *Sparsified SGD with Memory*, NeurIPS, 2018.
* S. P. Karimireddy, Q. Rebjock, S. U. Stich and M. Jaggi, *Error Feedback Fixes SignSGD and other
  Gradient Compression Schemes*, ICML, 2019.
-/

@[expose] public section

namespace Cslib.MachineLearning.ErrorFeedback

open Finset

section TopK

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Keeping some coordinates.** For a finite set $\iota$ of coordinates, a set $S \subseteq \iota$
and a vector $v \in \mathbb{R}^\iota$ with the Euclidean norm, the vector equal to $v$ on $S$ and to
$0$ elsewhere.

Source: introduced here, as notation. -/
noncomputable def keep (S : Finset ι) (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => if i ∈ S then v i else 0

/-- **Keeping $k$ coordinates of largest absolute value of a vector with $d$ coordinates loses at
most the share $1 - k/d$ of its squared norm.** For a finite set of $d$ coordinates, a vector $v$
with the Euclidean norm and a set $S$ of $k$ coordinates of largest absolute value (a set holding
largest weights for the weights $|v_i|$), ties broken in any way,
$\|v - v_S\|^2 \le (1 - k/d)\|v\|^2$, where $v_S$ keeps the coordinates in $S$. For an empty set of
coordinates both sides are $0$, since $0/0 = 0$ in Lean.

Source: S. U. Stich, J.-B. Cordonnier and M. Jaggi, *Sparsified SGD with Memory*, NeurIPS, 2018,
Lemma A.1, in substance. -/
theorem norm_sub_keep_sq (v : EuclideanSpace ℝ ι) {S : Finset ι}
    (hS : MathlibExt.IsTopSet (fun i => |v i|) S) :
    ‖v - keep S v‖ ^ 2 ≤ (1 - S.card / Fintype.card ι) * ‖v‖ ^ 2 := by
  have hsub : ‖v - keep S v‖ ^ 2 = ∑ j ∈ Sᶜ, v j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← sum_compl_add_sum S]
    have h1 : ∑ i ∈ S, ‖(v - keep S v) i‖ ^ 2 = 0 :=
      sum_eq_zero fun i hi => by simp [keep, hi]
    rw [h1, add_zero]
    exact sum_congr rfl fun j hj => by
      simp [keep, (mem_compl.1 hj), Real.norm_eq_abs, sq_abs]
  have hall : ‖v‖ ^ 2 = ∑ j ∈ Sᶜ, v j ^ 2 + ∑ i ∈ S, v i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← sum_compl_add_sum S]
    simp [Real.norm_eq_abs, sq_abs]
  set D := ∑ j ∈ Sᶜ, v j ^ 2
  set K := ∑ i ∈ S, v i ^ 2
  have hD : 0 ≤ D := sum_nonneg fun j _ => sq_nonneg _
  have hK : 0 ≤ K := sum_nonneg fun j _ => sq_nonneg _
  -- every dropped square is at most every kept one
  have hpair : (S.card : ℝ) * D ≤ (Sᶜ.card : ℝ) * K := by
    have h := sum_le_sum fun i (hi : i ∈ S) => sum_le_sum fun j (hj : j ∈ Sᶜ) =>
      sq_le_sq.2 (hS i hi j (mem_compl.1 hj))
    simp only [sum_const, nsmul_eq_mul, sum_comm (s := S) (t := Sᶜ)] at h
    rw [mul_sum, mul_sum]
    exact h
  rw [hsub, hall, card_compl] at *
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hd | hd
  · simp [hd]; linarith
  · have hdR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
    have hk : S.card ≤ Fintype.card ι := card_le_univ S
    rw [Nat.cast_sub hk] at hpair
    rw [sub_mul, one_mul, div_mul_eq_mul_div, le_sub_iff_add_le, ← le_sub_iff_add_le',
      div_le_iff₀ hdR]
    nlinarith

omit [DecidableEq ι] in
/-- **A fixed set of $k$ coordinates of largest absolute value.** For $k \le d$ and a vector $v$
with $d$ coordinates, a set of $k$ coordinates with the largest sum of absolute values, chosen once
for every $v$; for $k > d$, all coordinates.

Source: introduced here, as notation. -/
noncomputable def topSet (k : ℕ) (v : EuclideanSpace ℝ ι) : Finset ι :=
  if hk : k ≤ Fintype.card ι then
    (exists_max_image (powersetCard k (univ : Finset ι)) (fun S => ∑ i ∈ S, |v i|)
      (powersetCard_nonempty.2 (by rwa [card_univ]))).choose
  else univ

omit [DecidableEq ι] in
/-- **For $k \le d$, the chosen set has $k$ coordinates of largest absolute value.** For a vector
$v$ with $d$ coordinates and $k \le d$, the chosen set has $k$ elements and holds largest weights
for the weights $|v_i|$.

Source: derived here. -/
theorem topSet_spec (v : EuclideanSpace ℝ ι) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (topSet k v).card = k ∧ MathlibExt.IsTopSet (fun i => |v i|) (topSet k v) := by
  have h := (exists_max_image (powersetCard k (univ : Finset ι)) (fun S => ∑ i ∈ S, |v i|)
      (powersetCard_nonempty.2 (by rwa [card_univ]))).choose_spec
  let _ : DecidableEq ι := (Fintype.equivFin ι).decidableEq
  simp only [topSet, hk, ↓reduceDIte]
  set S := (exists_max_image (powersetCard k (univ : Finset ι)) (fun S => ∑ i ∈ S, |v i|)
      (powersetCard_nonempty.2 (by rwa [card_univ]))).choose
  have hcard : S.card = k := (mem_powersetCard.1 h.1).2
  refine ⟨hcard, fun y hy z hz => ?_⟩
  -- swapping `y` out and `z` in gives another set of `k` coordinates
  have hT : insert z (S.erase y) ∈ powersetCard k (univ : Finset ι) := by
    rw [mem_powersetCard, card_insert_of_notMem (fun h' => hz (mem_of_mem_erase h')),
      card_erase_of_mem hy, hcard]
    exact ⟨subset_univ _, Nat.sub_add_cancel (hcard ▸ card_pos.2 ⟨y, hy⟩)⟩
  have h2 := h.2 _ hT
  rw [sum_insert (fun h' => hz (mem_of_mem_erase h')), ← add_sum_erase S _ hy] at h2
  linarith

/-- **The top-$k$ compressor.** For a vector $v$ with $d$ coordinates, the vector that keeps the
coordinates of $v$ in the chosen set of $k$ coordinates of largest absolute value and sets the
others to $0$.

Source: S. U. Stich, J.-B. Cordonnier and M. Jaggi, *Sparsified SGD with Memory*, NeurIPS, 2018, in
substance. -/
noncomputable def topK (k : ℕ) (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  keep (topSet k v) v

/-- **For $k \le d$, the top-$k$ compressor keeps at least the share $k/d$ of the squared norm of
every vector.** For a finite set of $d$ coordinates, $k \le d$ and every vector $v$,
$\|C(v) - v\|^2 \le (1 - k/d)\|v\|^2$ for the top-$k$ compressor $C$.

Source: S. U. Stich, J.-B. Cordonnier and M. Jaggi, *Sparsified SGD with Memory*, NeurIPS, 2018, in
substance. -/
theorem norm_topK_sub_sq {k : ℕ} (hk : k ≤ Fintype.card ι) (v : EuclideanSpace ℝ ι) :
    ‖topK k v - v‖ ^ 2 ≤ (1 - k / Fintype.card ι) * ‖v‖ ^ 2 := by
  obtain ⟨hcard, htop⟩ := topSet_spec v hk
  have h := norm_sub_keep_sq v htop
  rw [hcard] at h
  rwa [topK, norm_sub_rev]

end TopK

section Feedback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Compressed steps with error feedback.** For a real normed space $E$, a compressor
$C : E \to E$, gradients $g_t(x)$ used at step $t$ at the point $x$, a step $\eta$ and a start
$x_0$, the pairs $(x_t, e_t)$ with $(x_0, e_0) = (x_0, 0)$ and

$$x_{t+1} = x_t - \eta \, C(e_t + g_t(x_t)),$$

$$e_{t+1} = e_t + g_t(x_t) - C(e_t + g_t(x_t)).$$

Source: F. Seide, H. Fu, J. Droppo, G. Li and D. Yu, *1-Bit Stochastic Gradient Descent and its
Application to Data-Parallel Distributed Training of Speech DNNs*, Interspeech, 2014, and S. U.
Stich, J.-B. Cordonnier and M. Jaggi, *Sparsified SGD with Memory*, NeurIPS, 2018, in substance. -/
def efState (C : E → E) (g : ℕ → E → E) (η : ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, 0)
  | t + 1 =>
    let s := efState C g η x₀ t
    (s.1 - η • C (s.2 + g t s.1), s.2 + g t s.1 - C (s.2 + g t s.1))

/-- **The virtual iterate moves by $-\eta g_t$, whatever the compressor and the gradients.** For
every compressor $C$, gradients $g_t(x)$, step $\eta$, start $x_0$ and step $t$,

$$x_{t+1} - \eta e_{t+1} = (x_t - \eta e_t) - \eta \, g_t(x_t).$$

The gradient is taken at $x_t$, not at the virtual iterate $x_t - \eta e_t$, so the virtual iterates
do not form a plain SGD path.

Source: S. U. Stich, J.-B. Cordonnier and M. Jaggi, *Sparsified SGD with Memory*, NeurIPS, 2018, in
substance. -/
theorem virtual_step (C : E → E) (g : ℕ → E → E) (η : ℝ) (x₀ : E) (t : ℕ) :
    (efState C g η x₀ (t + 1)).1 - η • (efState C g η x₀ (t + 1)).2 =
      ((efState C g η x₀ t).1 - η • (efState C g η x₀ t).2) - η • g t (efState C g η x₀ t).1 := by
  simp only [efState, smul_sub, smul_add]
  abel

/-- **For $\delta \in (0, 1]$ and gradients of norm at most $G$, the error is at most
$\sqrt{1-\delta}/(1 - \sqrt{1-\delta}) \, G$ and the iterate within $|\eta|$ times that of the
virtual iterate, at every step.** For a compressor with $\|C(v) - v\|^2 \le (1 - \delta)\|v\|^2$ for
all $v$, $0 < \delta \le 1$, gradients with $\|g_t(x)\| \le G$ for all $t$ and $x$, a step $\eta$, a
start $x_0$ and $e_0 = 0$, every step $t$ has
$\|e_t\| \le \sqrt{1-\delta}/(1 - \sqrt{1-\delta}) \, G$ and
$\|x_t - (x_t - \eta e_t)\| \le |\eta| \sqrt{1-\delta}/(1 - \sqrt{1-\delta}) \, G$.

Source: S. P. Karimireddy, Q. Rebjock, S. U. Stich and M. Jaggi, *Error Feedback Fixes SignSGD and
other Gradient Compression Schemes*, ICML, 2019, in substance. -/
theorem norm_error_le {C : E → E} {g : ℕ → E → E} {δ G : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hC : ∀ v, ‖C v - v‖ ^ 2 ≤ (1 - δ) * ‖v‖ ^ 2) (hG : ∀ t x, ‖g t x‖ ≤ G) (η : ℝ) (x₀ : E)
    (t : ℕ) :
    ‖(efState C g η x₀ t).2‖ ≤ √(1 - δ) / (1 - √(1 - δ)) * G ∧
      ‖(efState C g η x₀ t).1 - ((efState C g η x₀ t).1 - η • (efState C g η x₀ t).2)‖ ≤
        |η| * (√(1 - δ) / (1 - √(1 - δ)) * G) := by
  set q := √(1 - δ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]; linarith
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 0)
  set B := q / (1 - q) * G with hB
  have hBq : q * (B + G) = B := by
    rw [hB]; field_simp; ring
  -- one step of the error
  have hstep : ∀ v : E, ‖v - C v‖ ≤ q * ‖v‖ := fun v => by
    rw [← norm_neg, neg_sub, hq, ← Real.sqrt_sq (norm_nonneg (C v - v)),
      ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (hC v)
  have herr : ∀ t, ‖(efState C g η x₀ t).2‖ ≤ B := by
    intro t
    induction t with
    | zero =>
      rw [efState, norm_zero]
      positivity
    | succ t ih =>
      simp only [efState]
      calc _ ≤ q * ‖(efState C g η x₀ t).2 + g t (efState C g η x₀ t).1‖ := hstep _
        _ ≤ q * (B + G) := mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add ih (hG _ _))) hq0
        _ = B := hBq
  refine ⟨herr t, ?_⟩
  rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (herr t) (abs_nonneg η)

/-- **For $1 \le k \le d$ and gradients of norm at most $G$, the error of the top-$k$ compressor
with error feedback is at most $\sqrt{1-k/d}/(1 - \sqrt{1-k/d}) \, G$ at every step.** For a finite
set of $d$ coordinates, $1 \le k \le d$, gradients with $\|g_t(x)\| \le G$ for all $t$ and $x$, a
step $\eta$, a start $x_0$ and $e_0 = 0$, the errors of compressed steps with error feedback and the
top-$k$ compressor satisfy $\|e_t\| \le \sqrt{1-k/d}/(1 - \sqrt{1-k/d}) \, G$ for every $t$.

Source: derived here. -/
theorem norm_error_topK_le {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) {g : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {G : ℝ}
    (hG : ∀ t x, ‖g t x‖ ≤ G) (η : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    ‖(efState (topK k) g η x₀ t).2‖ ≤
      √(1 - k / Fintype.card ι) / (1 - √(1 - k / Fintype.card ι)) * G := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (hk1.trans hk)
  have hδ0 : (0 : ℝ) < k / Fintype.card ι := div_pos (by exact_mod_cast hk1) hd
  have hδ1 : (k : ℝ) / Fintype.card ι ≤ 1 := (div_le_one hd).2 (by exact_mod_cast hk)
  exact (norm_error_le hδ0 hδ1 (fun v => norm_topK_sub_sq hk v) hG η x₀ t).1

end Feedback

end Cslib.MachineLearning.ErrorFeedback

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Backpropagation
public import Mathlib.Algebra.Notation
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Piece-count bounds for univariate ReLU networks

Upper bounds on the number of affine pieces of univariate functions computed
by feedforward ReLU networks, following the lecture-notes account of piece
combination rules and the per-node induction (M. Telgarsky, deep learning
theory lecture notes, Section 5.2).

The combination rules formalized are those the per-node induction needs; the
general composition rule for arbitrary outer functions is not included, only
its ReLU instance.
-/

@[expose] public section

namespace Cslib.MachineLearning.DepthSeparationPieces

open Cslib.MachineLearning.Backpropagation

/-- **Bounded number of affine pieces.** A function $f : \mathbb R \to \mathbb R$ has at most $n$
affine pieces when there is a finite set $s$ of breakpoints with $|s| + 1 \le n$ such that for all
$x \le y \le z$ with no breakpoint strictly between $x$ and $z$,

$$(f(y) - f(x))(z - x) = (f(z) - f(x))(y - x).$$

This condition also applies on either side of all breakpoints, and on the whole real line if the
breakpoint set is empty. Minimality of the breakpoint set is not required. -/
def PiecesLE (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ s : Finset ℝ, s.card + 1 ≤ n ∧ ∀ (x y z : ℝ), x ≤ y → y ≤ z →
    (∀ p ∈ s, ¬(x < p ∧ p < z)) →
    (f y - f x) * (z - x) = (f z - f x) * (y - x)

/-- The input vector with every coordinate equal to `x`. -/
def inputVec (d : ℕ → ℕ) (x : ℝ) : EuclideanSpace ℝ (Fin (d 0)) :=
  WithLp.toLp 2 fun _ => x

/-- Every coordinate of `inputVec d x` equals `x`. -/
theorem inputVec_apply (d : ℕ → ℕ) (x : ℝ) (j : Fin (d 0)) :
    inputVec d x j = x := rfl

/-- **ReLU networks.** A network is a ReLU network if, for each layer, there exist weights and
biases such that on every input the layer applies their affine map followed by the coordinatewise
positive part. -/
def IsReluNet (d : ℕ → ℕ) (Nnet : Net d) : Prop :=
  ∀ (k : ℕ), ∃ (W : Fin (d (k + 1)) → Fin (d k) → ℝ)
    (b : Fin (d (k + 1)) → ℝ),
    ∀ (x : EuclideanSpace ℝ (Fin (d k))) (j : Fin (d (k + 1))),
      Nnet.layer k x j = ((∑ i, W j i * x i) + b j)⁺

/-- A ReLU network up to layer `n`: layers `0, ..., n - 1` apply `posPart`
coordinatewise after an affine map. These are exactly the layers that
`forward n` traverses. -/
def IsReluNetUpTo (d : ℕ → ℕ) (Nnet : Net d) (n : ℕ) : Prop :=
  ∀ k < n, ∃ (W : Fin (d (k + 1)) → Fin (d k) → ℝ)
    (b : Fin (d (k + 1)) → ℝ),
    ∀ (x : EuclideanSpace ℝ (Fin (d k))) (j : Fin (d (k + 1))),
      Nnet.layer k x j = ((∑ i, W j i * x i) + b j)⁺

/-- A full ReLU network is a ReLU network up to any bound. -/
theorem IsReluNet.isReluNetUpTo (d : ℕ → ℕ) (Nnet : Net d) (n : ℕ)
    (h : IsReluNet d Nnet) : IsReluNetUpTo d Nnet n :=
  fun k _ => h k

/-- No function has zero pieces: any breakpoint set gives at least one. -/
theorem piecesLE_zero_none (f : ℝ → ℝ) : ¬ PiecesLE 0 f := by
  rintro ⟨s, hsn, _⟩
  omega

/-- A constant function has one piece. -/
theorem piecesLE_const (c : ℝ) : PiecesLE 1 (fun _ => c) :=
  ⟨∅, by simp, fun _ _ _ _ _ _ => by ring⟩

/-- The identity has one piece. -/
theorem piecesLE_id : PiecesLE 1 id :=
  ⟨∅, by simp, fun x y z _ _ _ => mul_comm (y - x) (z - x)⟩

/-- An affine function has one piece. -/
theorem piecesLE_affine (a b : ℝ) : PiecesLE 1 (fun x => a * x + b) :=
  ⟨∅, by simp, fun _ _ _ _ _ _ => by ring⟩

/-- **The ReLU has at most two pieces.** The ReLU $x \mapsto \max(x, 0)$ has at most two affine
pieces. -/
theorem piecesLE_relu : PiecesLE 2 (fun x => x⁺) := by
  refine ⟨{0}, by simp, fun x y z hxy hyz hmem => ?_⟩
  rcases le_or_gt 0 x with hx | hx
  · simp only [posPart_eq_self.2 hx, posPart_eq_self.2 (hx.trans hxy),
      posPart_eq_self.2 (hx.trans (hxy.trans hyz))]
    ring
  · have hz : z ≤ 0 := not_lt.1 fun h => hmem 0 (Finset.mem_singleton_self 0) ⟨hx, h⟩
    simp only [posPart_eq_zero.2 hx.le, posPart_eq_zero.2 (hyz.trans hz), posPart_eq_zero.2 hz]
    ring

/-- Sum of two functions: piece bounds add (breakpoint union argument). -/
theorem piecesLE_add (n m : ℕ) (f g : ℝ → ℝ) :
    PiecesLE n f → PiecesLE m g → PiecesLE (n + m) (f + g) := by
  rintro ⟨s, hsn, hs⟩ ⟨t, htm, ht⟩
  refine ⟨s ∪ t, by have := Finset.card_union_le s t; omega, fun x y z hxy hyz hmem => ?_⟩
  have h1 := hs x y z hxy hyz fun p hp => hmem p (Finset.mem_union_left t hp)
  have h2 := ht x y z hxy hyz fun p hp => hmem p (Finset.mem_union_right s hp)
  simp only [Pi.add_apply]
  linear_combination h1 + h2

/-- **Scaling keeps the piece bound.** Multiplying a function by a real constant keeps its piece
bound: if $f$ has at most $n$ pieces, so does $c f$ for every $c \in \mathbb{R}$. -/
theorem piecesLE_smul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    PiecesLE n f → PiecesLE n (c • f) := by
  rintro ⟨s, hsn, hs⟩
  refine ⟨s, hsn, fun x y z hxy hyz hmem => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * hs x y z hxy hyz hmem

/-- **Constant shifts keep the piece bound.** Adding a real constant to a function keeps its piece
bound: if $f$ has at most $n$ pieces, so does $x \mapsto f(x) + c$ for every $c \in \mathbb{R}$. -/
theorem piecesLE_add_const (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    PiecesLE n f → PiecesLE n (fun x => f x + c) := by
  rintro ⟨s, hsn, hs⟩
  exact ⟨s, hsn, fun x y z hxy hyz hmem => by linear_combination hs x y z hxy hyz hmem⟩

/-- **Piece bounds add over a nonempty sum.** Let $S$ be a nonempty finite set. If each
$f_i : \mathbb{R} \to \mathbb{R}$, $i \in S$, has at most $n_i$ affine pieces, then
$x \mapsto \sum_{i \in S} f_i(x)$ has at most $\sum_{i \in S} n_i$ affine pieces. -/
theorem piecesLE_sum_nonempty (ι : Type*) (s : Finset ι)
    (n : ι → ℕ) (f : ι → ℝ → ℝ) (hne : s.Nonempty)
    (h : ∀ i ∈ s, PiecesLE (n i) (f i)) :
    PiecesLE (∑ i ∈ s, n i) (fun x => ∑ i ∈ s, f i x) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (Finset.mem_singleton_self a)
  | cons a t hat _ ih =>
    simp only [Finset.sum_cons]
    exact piecesLE_add _ _ _ _ (h a (Finset.mem_cons_self a t))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

/-- **Piece bound for an affine combination of positively many terms.** For $k \ge 1$ functions
$g_1, \dots, g_k : \mathbb R \to \mathbb R$, where $g_i$ has at most $n_i$ affine pieces, and for
real coefficients $a_1, \dots, a_k$ and $b$, the function $x \mapsto \sum_i a_i g_i(x) + b$ has at
most $\sum_i n_i$ affine pieces. -/
theorem piecesLE_sum_of_pos (k : ℕ) (n : Fin k → ℕ) (g : Fin k → ℝ → ℝ)
    (a : Fin k → ℝ) (b : ℝ) (h : ∀ i, PiecesLE (n i) (g i)) (hk : 0 < k) :
    PiecesLE (∑ i, n i) (fun x => (∑ i, a i * g i x) + b) := by
  have : NeZero k := ⟨hk.ne'⟩
  exact piecesLE_add_const _ b _ (piecesLE_sum_nonempty _ _ n (fun i x => a i * g i x)
    Finset.univ_nonempty fun i _ => piecesLE_smul _ (a i) _ (h i))

/-- **The affine combination rule fails for zero terms.** The [affine combination
rule](pieces-le-sum-of-pos.md) is false for zero terms: for $k = 0$ it would claim that the constant
function $x \mapsto b$ has at most $0$ pieces. -/
theorem piecesLE_sum_empty_false :
    ¬ ∀ (n : Fin 0 → ℕ) (g : Fin 0 → ℝ → ℝ) (a : Fin 0 → ℝ) (b : ℝ),
      (∀ i, PiecesLE (n i) (g i)) →
      PiecesLE (∑ i, n i) (fun x => (∑ i, a i * g i x) + b) :=
  fun h => piecesLE_zero_none _ (h (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) 0
    fun i => i.elim0)

/-- Monotonicity of the piece bound: a larger bound still works. -/
theorem piecesLE_mono (n m : ℕ) (f : ℝ → ℝ) (hle : n ≤ m)
    (h : PiecesLE n f) : PiecesLE m f := by
  obtain ⟨s, hsn, hs⟩ := h
  exact ⟨s, hsn.trans hle, hs⟩

/-- **Piece bound for an affine combination.** Let $g_1, \dots, g_k : \mathbb{R} \to \mathbb{R}$ be
piecewise affine, with $g_i$ having at most $n_i$ pieces, and let
$a_1, \dots, a_k, b \in \mathbb{R}$. Then $x \mapsto \sum_i a_i g_i(x) + b$ is piecewise affine with
at most $\max\bigl(\sum_i n_i, 1\bigr)$ pieces. The family may be empty. -/
theorem piecesLE_sum (k : ℕ) (n : Fin k → ℕ) (g : Fin k → ℝ → ℝ)
    (a : Fin k → ℝ) (b : ℝ) (h : ∀ i, PiecesLE (n i) (g i)) :
    PiecesLE (max (∑ i, n i) 1) (fun x => (∑ i, a i * g i x) + b) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa using piecesLE_const b
  · exact piecesLE_mono _ _ _ (Nat.le_max_left _ _) (piecesLE_sum_of_pos _ n g a b h hk)

/-- **ReLU after a piecewise affine function.** If $h : \mathbb{R} \to \mathbb{R}$ has at most $n$
affine pieces, then $x \mapsto \max(h(x), 0)$ has at most $2n$ affine pieces. -/
theorem piecesLE_relu_comp (n : ℕ) (h : ℝ → ℝ) :
    PiecesLE n h → PiecesLE (2 * n) (fun x => (h x)⁺) := by
  rintro ⟨s, hsn, hs⟩
  -- the zeros `r` of `h` for which some open interval around `r` has no breakpoint inside and a
  -- left end where `h` is nonzero: there is at most one for each number of breakpoints below `r`
  let Z : Set ℝ := {r | h r = 0 ∧ ∃ a b, a < r ∧ r < b ∧ h a ≠ 0 ∧ ∀ p ∈ s, ¬(a < p ∧ p < b)}
  have hmaps : Set.MapsTo (fun r => (s.filter (· < r)).card) Z (Finset.range (s.card + 1)) :=
    fun r _ => Finset.mem_coe.2 (Finset.mem_range_succ_iff.2 (Finset.card_filter_le _ _))
  have hinj : Set.InjOn (fun r => (s.filter (· < r)).card) Z := by
    intro r hr r' hr' heq
    by_contra hne
    wlog hlt : r < r' generalizing r r'
    · exact this hr' hr heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    obtain ⟨hr0, a, b, har, hrb, ha0, hab⟩ := hr
    obtain ⟨hr0', a', b', har', hrb', -, hab'⟩ := hr'
    have hno : ∀ p ∈ s, ¬(a < p ∧ p < b') := by
      rintro p hp ⟨hap, hpb⟩
      have hrp : r ≤ p := not_lt.1 fun h => hab p hp ⟨hap, h.trans hrb⟩
      have hpr : p < r' := not_le.1 fun h => hab' p hp ⟨har'.trans_le h, hpb⟩
      refine (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun q hq => ?_).2
        ⟨p, Finset.mem_filter.2 ⟨hp, hpr⟩, fun h =>
          ((Finset.mem_filter.1 h).2.trans_le hrp).false⟩)).ne heq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, hq.2.trans hlt⟩
    have h1 := hs a r b' har.le (hlt.trans hrb').le hno
    have h2 := hs a r' b' (har.trans hlt).le hrb'.le hno
    rw [hr0] at h1
    rw [hr0'] at h2
    have h3 : h b' - h a = 0 := (mul_eq_zero.1 (by linear_combination h1 - h2 :
      (h b' - h a) * (r' - r) = 0)).resolve_right (sub_pos.2 hlt).ne'
    rw [h3, zero_mul, zero_sub] at h1
    exact ha0 (neg_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right
      (sub_pos.2 (har.trans (hlt.trans hrb'))).ne'))
  have hZ : Z.Finite := Set.Finite.of_injOn hmaps hinj (Finset.finite_toSet _)
  refine ⟨s ∪ hZ.toFinset, ?_, fun x y z hxy hyz hmem => ?_⟩
  · have h1 := Finset.card_union_le s hZ.toFinset
    have h2 := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Finset.card_range, Set.ncard_eq_toFinset_card _ hZ] at h2
    omega
  have hsave : ∀ p ∈ s, ¬(x < p ∧ p < z) := fun p hp => hmem p (Finset.mem_union_left _ hp)
  have heq := hs x y z hxy hyz hsave
  rcases (hxy.trans hyz).eq_or_lt with rfl | hxz
  · rw [le_antisymm hyz hxy]
  have hy : h y * (z - x) = h x * (z - y) + h z * (y - x) := by linear_combination heq
  by_cases hc : 0 ≤ h x * h z
  · rcases mul_nonneg_iff.1 hc with ⟨hx0, hz0⟩ | ⟨hx0, hz0⟩
    · have hy0 : 0 ≤ h y := nonneg_of_mul_nonneg_left (hy ▸ add_nonneg
        (mul_nonneg hx0 (sub_nonneg.2 hyz)) (mul_nonneg hz0 (sub_nonneg.2 hxy))) (sub_pos.2 hxz)
      simpa only [posPart_eq_self.2 hx0, posPart_eq_self.2 hy0, posPart_eq_self.2 hz0] using heq
    · have hy0 : h y ≤ 0 := nonpos_of_mul_nonpos_left (hy ▸ add_nonpos
        (mul_nonpos_of_nonpos_of_nonneg hx0 (sub_nonneg.2 hyz))
        (mul_nonpos_of_nonpos_of_nonneg hz0 (sub_nonneg.2 hxy))) (sub_pos.2 hxz)
      simp only [posPart_eq_zero.2 hx0, posPart_eq_zero.2 hy0, posPart_eq_zero.2 hz0]
      ring
  -- `h x` and `h z` have opposite signs, so `h` vanishes at some `r` in `(x, z)`, which is in `Z`
  · obtain ⟨r, hxr, hrz, hr0⟩ : ∃ r, x < r ∧ r < z ∧ h r = 0 := by
      rw [not_le] at hc
      have hd : h x - h z ≠ 0 := fun h0 => by
        rw [sub_eq_zero.1 h0] at hc
        exact (mul_self_nonneg _).not_gt hc
      have h1 : 0 < h x / (h x - h z) ∧ h x / (h x - h z) < 1 := by
        rcases mul_neg_iff.1 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
        · exact ⟨div_pos_of_neg_of_neg h1 (by linarith), (div_lt_one_of_neg (by linarith)).2
            (by linarith)⟩
      have hzx := sub_pos.2 hxz
      have hxr : x < x + h x / (h x - h z) * (z - x) := by nlinarith
      have hrz : x + h x / (h x - h z) * (z - x) < z := by nlinarith
      refine ⟨_, hxr, hrz, (mul_eq_zero.1 ?_).resolve_right hzx.ne'⟩
      linear_combination hs x _ z hxr.le hrz.le hsave - (z - x) * mul_div_cancel₀ (h x) hd
    exact (hmem r (Finset.mem_union_right _ (hZ.mem_toFinset.2
      ⟨hr0, x, z, hxr, hrz, fun h0 => hc (by simp [h0]), hsave⟩)) ⟨hxr, hrz⟩).elim

/-- **Piece-count bound for a node of a ReLU network.** Let a network with layer widths
$d_0, d_1, \dots$ have input width $d_0 = 1$, and let it be a ReLU network through layer $i$, with
$d_k > 0$ for every $k < i$. Then, as a function of the real input $x$, the output of each node $j$
of layer $i$ has at most $2^i \prod_{k=1}^{i-1} d_k$ affine pieces. Widths after layer $i$ are
unconstrained. -/
theorem node_piecesLE (d : ℕ → ℕ) (Nnet : Net d) (i : ℕ)
    (hN : IsReluNetUpTo d Nnet i) (hd0 : d 0 = 1) (hpos : ∀ j < i, 0 < d j)
    (j : Fin (d i)) :
    PiecesLE ((2 ^ i) * ∏ k ∈ Finset.Icc 1 (i - 1), d k)
      (fun x => (Nnet.forward i (inputVec d x)) j) := by
  induction i with
  | zero => exact piecesLE_mono 1 _ _ (by simp) piecesLE_id
  | succ i ih =>
    obtain ⟨W, b, hWb⟩ := hN i i.lt_succ_self
    have hsum := piecesLE_sum _ _ _ (W j) (b j)
      fun k => ih (fun k hk => hN k (hk.trans i.lt_succ_self))
        (fun j hj => hpos j (hj.trans i.lt_succ_self)) k
    have hB : 1 ≤ d i * (2 ^ i * ∏ k ∈ Finset.Icc 1 (i - 1), d k) :=
      one_le_mul (hpos i i.lt_succ_self) (one_le_mul Nat.one_le_two_pow
        (Finset.one_le_prod fun k hk => hpos k (by have := Finset.mem_Icc.1 hk; omega)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, max_eq_left hB] at hsum
    have hprod : ∏ k ∈ Finset.Icc 1 i, d k = (∏ k ∈ Finset.Icc 1 (i - 1), d k) * d i := by
      cases i with
      | zero => simp [hd0]
      | succ i => exact Finset.prod_Icc_succ_top (by omega) d
    simp only [Net.forward, hWb]
    refine piecesLE_mono _ _ _ (le_of_eq ?_) (piecesLE_relu_comp _ _ hsum)
    rw [Nat.add_sub_cancel, hprod]
    ring

/-- Arithmetic-geometric mean corollary: a product is bounded by the
`L`-th power of the mean, for `L` positive terms. -/
private theorem prod_le_mean_pow (ι : Type*) (s : Finset ι) (w : ι → ℝ) (L : ℕ)
    (hcard : s.card = L) (hL : 0 < L) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∏ i ∈ s, w i ≤ ((∑ i ∈ s, w i) / (L : ℝ)) ^ L := by
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  have hAM := Real.geom_mean_le_arith_mean_weighted s (fun _ => (L : ℝ)⁻¹) w
    (fun _ _ => by positivity) (by simp [hcard, hL0]) hw
  rw [← Finset.mul_sum, inv_mul_eq_div] at hAM
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀
    (Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hw i hi) _) hAM L)
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i hi => (Real.rpow_inv_natCast_pow (hw i hi) hL.ne').symm

/-- **Piece-count bound for univariate ReLU networks.** Let a ReLU network have $L \ge 1$ layers
with widths $d_0, d_1, \dots$, where the input and output widths are $d_0 = d_L = 1$ and $d_j > 0$
for every $j < L$. Then the real function computed by its first $L$ layers is piecewise affine with
at most $n$ pieces for some $n \le \left(2 \sum_{i=1}^{L} d_i / L\right)^L$. Widths after layer $L$
are unconstrained and may be zero. -/
theorem net_piecesLE (d : ℕ → ℕ) (Nnet : Net d) (L : ℕ)
    (hN : IsReluNetUpTo d Nnet L) (hd0 : d 0 = 1) (hdL : d L = 1) (hL : 0 < L)
    (hpos : ∀ j < L, 0 < d j) :
    ∃ n : ℕ, PiecesLE n (fun x => (Nnet.forward L (inputVec d x)) ⟨0, by omega⟩) ∧
      (n : ℝ) ≤ (2 * ((∑ i ∈ Finset.Icc 1 L, d i) : ℝ) / (L : ℝ)) ^ L := by
  refine ⟨_, node_piecesLE d Nnet L hN hd0 hpos ⟨0, by omega⟩, ?_⟩
  have hprod : ∏ k ∈ Finset.Icc 1 L, d k = ∏ k ∈ Finset.Icc 1 (L - 1), d k := by
    obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' hL
    rw [Finset.prod_Icc_succ_top (by omega), hdL, mul_one, Nat.add_sub_cancel]
  rw [← hprod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod, mul_div_assoc, mul_pow]
  gcongr
  exact prod_le_mean_pow _ _ _ _ (by simp) hL fun k _ => Nat.cast_nonneg _

end Cslib.MachineLearning.DepthSeparationPieces

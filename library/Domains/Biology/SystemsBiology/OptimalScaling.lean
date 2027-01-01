/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal scaling for qualitative data

For fixed simulated readouts, `optimalScaling` gives the projection onto category intervals,
the reduction to shared cuts, the difference parametrisation and convexity. Categories are
numbered from zero. No category is required to contain an observation.

## References

* [L. Schmiester, D. Weindl and J. Hasenauer, *Parameterization of mechanistic models from
  qualitative data using an efficient optimal scaling approach* (§2, equations 5–14, Lemma 1
  and Theorems 1–3) (not read; unverified)][schmiester2020scaling]
-/

@[expose] public section

noncomputable section

namespace Biology.OptimalScaling

open Finset

variable {ι : Type*} [Fintype ι] {K : ℕ}

/-- **Feasible bounds in optimal scaling.** Pairs of real lower and upper bounds for $K$
ordered categories. Each interval has width
at least $s$ and each earlier upper bound lies at least $g$ below each later lower bound.
For nonnegative $g,s$ this is the same as requiring the separation only between neighbours. -/
def bounds (K : ℕ) (g s : ℝ) : Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
  {b | (∀ i, b.1 i + s ≤ b.2 i) ∧ ∀ i j, i < j → b.2 i + g ≤ b.1 j}

/-- **Optimal scaling loss.** For a finite family of observations with category labels $c_i$,
real readouts $y_i$ and real weights $w_i$, sum the weighted squares of the positive parts of
the two violations $l_{c_i}-y_i$ and $y_i-u_{c_i}$ of the supplied lower and upper bounds. -/
def loss (c : ι → Fin K) (y w : ι → ℝ) (b : (Fin K → ℝ) × (Fin K → ℝ)) : ℝ :=
  ∑ i, w i * (max 0 (b.1 (c i) - y i) ^ 2 + max 0 (y i - b.2 (c i)) ^ 2)

/-- **Feasible cuts in optimal scaling.** The $K+1$ real cuts start at $a$, end at $z$,
and each successive difference is at least $h$. -/
def cuts (K : ℕ) (a z h : ℝ) : Set (Fin (K + 1) → ℝ) :=
  {u | u 0 = a ∧ u (Fin.last K) = z ∧ ∀ i : Fin K, u i.castSucc + h ≤ u i.succ}

/-- **Category bounds from cuts.** From real cuts $u_0,\ldots,u_K$ and gap $g$, give
category $i$ the bounds $u_i+g,u_{i+1}$, numbering categories from zero. -/
def intervals (g : ℝ) (u : Fin (K + 1) → ℝ) : (Fin K → ℝ) × (Fin K → ℝ) :=
  (fun i => u i.castSucc + g, fun i => u i.succ)

/-- **Cuts from differences in optimal scaling.** For $K$ real differences and initial cut
$a$, cut $j$ adds the first $j$ differences to $a$, for $0\le j\le K$. -/
def cumulative (a : ℝ) (d : Fin K → ℝ) (j : Fin (K + 1)) : ℝ :=
  a + ∑ i : Fin K with i.castSucc < j, d i

private lemma cumulative_step (a : ℝ) (d : Fin K → ℝ) (i : Fin K) :
    cumulative a d i.succ = cumulative a d i.castSucc + d i := by
  have he : (univ.filter fun j : Fin K => j.castSucc < i.succ) =
      insert i (univ.filter fun j : Fin K => j.castSucc < i.castSucc) := by
    ext j
    simp [le_iff_eq_or_lt]
  unfold cumulative
  rw [he, sum_insert (by simp)]
  ring

private lemma cumulative_image (K : ℕ) (a z h : ℝ) :
    cumulative a '' {d : Fin K → ℝ | (∀ i, h ≤ d i) ∧ a + ∑ i, d i = z} = cuts K a z h := by
  have first (d : Fin K → ℝ) : cumulative a d 0 = a := by simp [cumulative]
  have last (d : Fin K → ℝ) : cumulative a d (Fin.last K) = a + ∑ i, d i := by
    simp [cumulative, Fin.castSucc_lt_last]
  ext u
  constructor
  · rintro ⟨d, ⟨hd, hz⟩, rfl⟩
    exact ⟨first d, (last d).trans hz, fun i => by rw [cumulative_step]; gcongr; exact hd i⟩
  · rintro ⟨ha, hz, hu⟩
    let d := fun i : Fin K => u i.succ - u i.castSucc
    have he : cumulative a d = u := by
      funext j
      induction j using Fin.induction with
      | zero => exact (first d).trans ha.symm
      | succ i ih => rw [cumulative_step, ih]; exact add_sub_cancel _ _
    refine ⟨d, ⟨fun i => ?_, (last d).symm.trans ?_⟩, he⟩
    · exact le_sub_iff_add_le'.mpr (hu i)
    · rw [he, hz]

private lemma projection (l u y : ℝ) (h : l ≤ u) :
    let p := min (max y l) u
    p ∈ Set.Icc l u ∧ (p - y) ^ 2 = max 0 (l - y) ^ 2 + max 0 (y - u) ^ 2 ∧
      ∀ t ∈ Set.Icc l u, (p - y) ^ 2 ≤ (t - y) ^ 2 := by
  refine ⟨⟨le_min (le_max_right ..) h, min_le_right ..⟩, ?_⟩
  rcases le_total y l with hl | hl
  · rw [max_eq_right hl, min_eq_left h, max_eq_right (sub_nonneg.mpr hl),
      max_eq_left (sub_nonpos.mpr (hl.trans h))]
    exact ⟨by ring, fun t ht => pow_le_pow_left₀ (sub_nonneg.mpr hl) (by gcongr; exact ht.1) 2⟩
  rw [max_eq_left hl, max_eq_left (sub_nonpos.mpr hl)]
  rcases le_total y u with hu | hu
  · rw [min_eq_left hu, max_eq_left (sub_nonpos.mpr hu), sub_self]
    exact ⟨by ring, fun t _ => by simpa using sq_nonneg (t - y)⟩
  rw [min_eq_right hu, max_eq_right (sub_nonneg.mpr hu), ← neg_sq (u - y), neg_sub]
  refine ⟨by ring, fun t ht => ?_⟩
  rw [← neg_sq (t - y), neg_sub]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hu) (by gcongr; exact ht.2) 2

private lemma convex_loss (c : ι → Fin K) (y w : ι → ℝ) (hw : ∀ i, 0 < w i)
    {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} (hs : Convex ℝ S)
    (f : E → (Fin K → ℝ) × (Fin K → ℝ))
    (hf : ∀ x z : E, ∀ a b : ℝ, a + b = 1 → f (a • x + b • z) = a • f x + b • f z) :
    ConvexOn ℝ S (fun x => loss c y w (f x)) := by
  refine ⟨hs, ?_⟩
  intro x hx z hz a b ha hb hab
  simp only [loss, smul_eq_mul, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hl : ConvexOn ℝ S (fun t => (f t).1 (c i) - y i) := by
    refine ⟨hs, fun p _ q _ r s _ _ hrs => ?_⟩
    simp only [hf p q r s hrs, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linarith only [congrArg (· * y i) hrs]
  have hu : ConvexOn ℝ S (fun t => y i - (f t).2 (c i)) := by
    refine ⟨hs, fun p _ q _ r s _ _ hrs => ?_⟩
    simp only [hf p q r s hrs, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linarith only [congrArg (· * y i) hrs]
  have hinge {v : E → ℝ} (hv : ConvexOn ℝ S v) : ConvexOn ℝ S (fun t => max 0 (v t) ^ 2) :=
    ((convexOn_const (0 : ℝ) hs).sup hv).pow (fun _ _ => le_max_left ..) 2
  exact (((hinge hl).add (hinge hu)).smul (hw i).le).2 hx hz ha hb hab

private lemma cuts_mono {a z h : ℝ} {u : Fin (K + 1) → ℝ} (hh : 0 ≤ h)
    (hu : u ∈ cuts K a z h) : Monotone u :=
  Fin.monotone_iff_le_succ.mpr fun i => (le_add_of_nonneg_right hh).trans (hu.2.2 i)

private lemma compact_cuts (K : ℕ) (a z h : ℝ) (hh : 0 ≤ h) : IsCompact (cuts K a z h) := by
  have hc : IsClosed (cuts K a z h) := by
    simp only [cuts, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_eq (continuous_apply _) continuous_const).inter
      ((isClosed_eq (continuous_apply _) continuous_const).inter
        (isClosed_iInter fun i => isClosed_le ((continuous_apply _).add continuous_const)
          (continuous_apply _)))
  apply (isCompact_Icc (a := fun _ : Fin (K + 1) => a) (b := fun _ => z)).of_isClosed_subset hc
  intro u hu
  exact ⟨fun i => hu.1.ge.trans (cuts_mono hh hu (Fin.zero_le i)),
    fun i => (cuts_mono hh hu (Fin.le_last i)).trans hu.2.1.le⟩

-- Clip the old upper bounds between two ramps of slope g + s. The bottom ramp
-- leaves room below every readout and the top ramp leaves room above every readout.
private lemma reduce_bounds (c : ι → Fin K) (y w : ι → ℝ) (hw : ∀ i, 0 < w i)
    {g s m M : ℝ} (hg : 0 ≤ g) (hs : 0 ≤ s) (hm : ∀ i, m ≤ y i) (hM : ∀ i, y i ≤ M)
    (hmM : m ≤ M) (hK : 0 < K) {b : (Fin K → ℝ) × (Fin K → ℝ)} (hb : b ∈ bounds K g s) :
    ∃ u ∈ cuts K (m - K * (g + s)) (M + K * (g + s)) (g + s),
      loss c y w (intervals g u) ≤ loss c y w b := by
  let h := g + s
  have hh : 0 ≤ h := add_nonneg hg hs
  let A := fun j : Fin (K + 1) => m - (K - (j.val : ℝ)) * h
  let Z := fun j : Fin (K + 1) => M + j.val * h
  have hA (j) : A j ≤ m := sub_le_self _ (mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)) hh)
  have hZ (j) : M ≤ Z j := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)
  have hAZ (j) := (hA j).trans (hmM.trans (hZ j))
  have stepA (i : Fin K) : A i.castSucc + h = A i.succ := by simp [A]; ring
  have stepZ (i : Fin K) : Z i.castSucc + h = Z i.succ := by simp [Z]; ring
  let old : Fin (K + 1) → ℝ := Fin.cons (A 0) b.2
  let u := fun j => if j = Fin.last K then Z j else max (A j) (min (Z j) (old j))
  have left (i : Fin K) : u i.castSucc ≤ max (A i.castSucc) (b.1 i - g) ∧
      u i.castSucc ≤ Z i.castSucc := by
    simp only [u, ite_eq_right (Fin.castSucc_lt_last i).ne]
    refine ⟨max_le (le_max_left ..) ((min_le_right ..).trans ?_), max_le (hAZ _) (min_le_left ..)⟩
    rcases Fin.eq_zero_or_eq_succ i.castSucc with hi | ⟨j, hj⟩
    · rw [hi]; exact le_max_left ..
    · have hji := Fin.succ_le_castSucc_iff.mp hj.ge
      rw [hj, show old j.succ = b.2 j from Fin.cons_succ ..]
      exact (le_sub_iff_add_le.mpr (hb.2 j i hji)).trans (le_max_right ..)
  have right (i : Fin K) : A i.succ ≤ u i.succ ∧ min (Z i.succ) (b.2 i) ≤ u i.succ := by
    unfold u
    split
    · exact ⟨hAZ _, min_le_left ..⟩
    · rw [show old i.succ = b.2 i from Fin.cons_succ ..]
      exact ⟨le_max_left .., le_max_right ..⟩
  refine ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hn : (0 : Fin (K + 1)) ≠ Fin.last K := by simp [Fin.ext_iff, hK.ne]
    simp [u, hn, old, A, h]
  · simp [u, Z, h]
  · intro i
    change u i.castSucc + h ≤ u i.succ
    rcases le_max_iff.mp (left i).1 with hl | hl
    · exact (add_le_add_left hl h).trans ((stepA i).le.trans (right i).1)
    · refine le_trans (le_min ?_ ?_) (right i).2
      · exact (add_le_add_left (left i).2 h).trans (stepZ i).le
      · unfold h; linarith only [hl, hb.1 i]
  · apply sum_le_sum
    intro i _
    let k := c i
    apply mul_le_mul_of_nonneg_left _ (hw i).le
    apply add_le_add <;> apply pow_le_pow_left₀ (le_max_left ..) <;> apply max_le (le_max_left ..)
    · change u k.castSucc + g - y i ≤ max 0 (b.1 k - y i)
      rcases le_max_iff.mp (left k).1 with hl | hl
      · apply le_max_of_le_left
        have he : A k.castSucc + (g + s) ≤ m := (stepA k).le.trans (hA _)
        linarith only [hl, he, hs, hm i]
      · exact le_max_of_le_right (by linarith only [hl])
    · change y i - u k.succ ≤ max 0 (y i - b.2 k)
      rcases min_le_iff.mp (right k).2 with hu | hu
      · exact le_max_of_le_left (sub_nonpos.mpr ((hM i).trans ((hZ _).trans hu)))
      · exact le_max_of_le_right (sub_le_sub_left hu _)

private lemma zero_iff [Nonempty ι] (c : ι → Fin K) (y w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (b : (Fin K → ℝ) × (Fin K → ℝ)) (hb : b ∈ bounds K 0 0)
    (hmin : IsMinOn (loss c y w) (bounds K 0 0) b) :
    loss c y w b = 0 ↔ ∀ i j, c i < c j → y i ≤ y j := by
  have hn (i : ι) (_ : i ∈ univ) :
      0 ≤ w i * (max 0 (b.1 (c i) - y i) ^ 2 + max 0 (y i - b.2 (c i)) ^ 2) :=
    mul_nonneg (hw i).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  constructor
  · intro hz
    have inside (i : ι) : y i ∈ Set.Icc (b.1 (c i)) (b.2 (c i)) := by
      have he := (sum_eq_zero_iff_of_nonneg hn).mp hz i (mem_univ i)
      have he' := (mul_eq_zero.mp he).resolve_left (hw i).ne'
      rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
        sq_eq_zero_iff] at he'
      exact ⟨sub_nonpos.mp ((le_max_right ..).trans he'.1.le),
        sub_nonpos.mp ((le_max_right ..).trans he'.2.le)⟩
    intro i j hij
    exact (inside i).2.trans ((by simpa using hb.2 _ _ hij : b.2 (c i) ≤ b.1 (c j)).trans
      (inside j).1)
  · intro ho
    -- Use the largest readout in earlier categories, or the global minimum if none.
    let m := univ.inf' univ_nonempty y
    let v := fun (k : Fin (K + 1)) (i : ι) => if (c i).castSucc < k then y i else m
    let u := fun k => univ.sup' univ_nonempty (v k)
    have hm (i) : m ≤ y i := inf'_le _ (mem_univ i)
    have mono : Monotone u := by
      intro j k hjk
      refine (sup'_le_iff _ _).mpr fun i hi => le_trans ?_ (le_sup' (v k) hi)
      unfold v
      split_ifs with h h' <;> first | exact le_rfl | exact hm i | exact (h' (h.trans_le hjk)).elim
    have hu : intervals 0 u ∈ bounds K 0 0 := by
      simp only [bounds, intervals, Set.mem_ofPred_eq, add_zero]
      exact ⟨fun i => mono (Fin.castSucc_le_succ i),
        fun _ _ h => mono (Fin.succ_le_castSucc_iff.mpr h)⟩
    apply le_antisymm _ (sum_nonneg hn)
    apply (isMinOn_iff.mp hmin _ hu).trans_eq
    apply sum_eq_zero
    intro i hi
    have hl : u (c i).castSucc ≤ y i := by
      refine (sup'_le_iff _ _).mpr fun j _ => ?_
      simp only [v, Fin.castSucc_lt_castSucc_iff]
      split
      · exact ho j i ‹_›
      · exact hm i
    have hr : y i ≤ u (c i).succ := by
      calc
        y i = v (c i).succ i := by simp [v]
        _ ≤ u (c i).succ := le_sup' _ hi
    simp [intervals, max_eq_left (sub_nonpos.mpr hl), max_eq_left (sub_nonpos.mpr hr)]

private lemma convex_problems (c : ι → Fin K) (y w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (g s a z : ℝ) :
    ConvexOn ℝ (bounds K g s) (loss c y w) ∧
    ConvexOn ℝ (cuts K a z (g + s)) (fun u => loss c y w (intervals g u)) ∧
    ConvexOn ℝ {d : Fin K → ℝ | (∀ i, g + s ≤ d i) ∧ a + ∑ i, d i = z}
      (fun d => loss c y w (intervals g (cumulative a d))) := by
  have mix {r t x y p q h : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (he : r + t = 1)
      (hx : x + h ≤ p) (hy : y + h ≤ q) : r * x + t * y + h ≤ r * p + t * q := by
    linarith only [mul_le_mul_of_nonneg_left hx hr, mul_le_mul_of_nonneg_left hy ht,
      congrArg (· * h) he]
  have aff (u v : Fin (K + 1) → ℝ) (r t : ℝ) (he : r + t = 1) :
      intervals g (r • u + t • v) = r • intervals g u + t • intervals g v := by
    ext i <;> simp [intervals]
    linarith only [congrArg (· * g) he]
  refine ⟨convex_loss c y w hw ?_ id (by intros; rfl),
    convex_loss c y w hw ?_ (intervals g) aff,
    convex_loss c y w hw ?_ (fun d => intervals g (cumulative a d)) ?_⟩
  · intro x hx y hy r t hr ht he
    exact ⟨fun i => mix hr ht he (hx.1 i) (hy.1 i),
      fun i j hij => mix hr ht he (hx.2 i j hij) (hy.2 i j hij)⟩
  · intro u hu v hv r t hr ht he
    refine ⟨?_, ?_, fun i => mix hr ht he (hu.2.2 i) (hv.2.2 i)⟩
    · simp [hu.1, hv.1, ← add_mul, he]
    · simp [hu.2.1, hv.2.1, ← add_mul, he]
  · intro d hd e he r t hr ht hrt
    constructor
    · intro i
      change g + s ≤ r * d i + t * e i
      linarith only [mul_le_mul_of_nonneg_left (hd.1 i) hr,
        mul_le_mul_of_nonneg_left (he.1 i) ht, congrArg (· * (g + s)) hrt]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      linarith only [congrArg (r * ·) hd.2, congrArg (t * ·) he.2,
        congrArg (· * a) hrt, congrArg (· * z) hrt]
  · intro d e r t he
    rw [← aff _ _ _ _ he]
    congr 1
    funext i
    simp only [cumulative, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    linarith only [congrArg (· * a) he]

/-- **Reduction and convexity of optimal scaling.** Fix a nonempty finite set of simulated
readouts $y_i$ at one parameter value, positive weights $w_i$ and labels $c_i$ in $K$ ordered
categories. Clipping each readout to its category interval minimises weighted squared error
for fixed bounds and gives `loss`. Without gap or width requirements the optimal error is
zero exactly when every readout in a strictly earlier category is at most every later one.

For any minimum gap $g$ and width $s$, both nonnegative, put $h=g+s$. Fix the first cut at
$\min_i y_i-Kh$ and the last at $\max_i y_i+Kh$. A minimum over cuts spaced by at least $h$
exists, and every such minimiser gives optimal bounds $[u_j+g,u_{j+1}]$ for category $j$.
Thus only the $K-1$ interior cuts are free; at $g=s=0$ neighbouring intervals meet. Equivalently
use the $K$ increments, each at least $h$, with their sum fixed by the endpoints. The objectives
on the feasible bounds, cuts and increments are all convex on convex domains.

Source: [L. Schmiester, D. Weindl and J. Hasenauer, *Parameterization of mechanistic models from
qualitative data using an efficient optimal scaling approach* (§2, equations 5–14, Lemma 1 and
Theorems 1–3) (not read; unverified)][schmiester2020scaling]. -/
theorem optimalScaling [Nonempty ι] (c : ι → Fin K) (y w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (∀ b : (Fin K → ℝ) × (Fin K → ℝ), (∀ k, b.1 k ≤ b.2 k) →
      let P := {t : ι → ℝ | ∀ i, t i ∈ Set.Icc (b.1 (c i)) (b.2 (c i))}
      let p := fun i => min (max (y i) (b.1 (c i))) (b.2 (c i))
      let F := fun t : ι → ℝ => ∑ i, w i * (t i - y i) ^ 2
      p ∈ P ∧ F p = loss c y w b ∧ IsMinOn F P p) ∧
    (∀ b ∈ bounds K 0 0, IsMinOn (loss c y w) (bounds K 0 0) b →
      (loss c y w b = 0 ↔ ∀ i j, c i < c j → y i ≤ y j)) ∧
    ∀ g s : ℝ, 0 ≤ g → 0 ≤ s →
      let a := univ.inf' univ_nonempty y - K * (g + s)
      let z := univ.sup' univ_nonempty y + K * (g + s)
      let U := cuts K a z (g + s)
      let D := {d : Fin K → ℝ | (∀ i, g + s ≤ d i) ∧ a + ∑ i, d i = z}
      let R := fun u => loss c y w (intervals g u)
      (∃ u ∈ U, IsMinOn R U u) ∧
      (∀ u ∈ U, IsMinOn R U u → intervals g u ∈ bounds K g s ∧
        IsMinOn (loss c y w) (bounds K g s) (intervals g u)) ∧
      cumulative a '' D = U ∧ ConvexOn ℝ (bounds K g s) (loss c y w) ∧
      ConvexOn ℝ U R ∧ ConvexOn ℝ D (fun d => R (cumulative a d)) := by
  refine ⟨?_, zero_iff c y w hw, ?_⟩
  · intro b hb P p F
    have hp (i) := projection _ _ (y i) (hb (c i))
    refine ⟨fun i => (hp i).1, sum_congr rfl (fun i _ => congrArg (w i * ·) (hp i).2.1),
      isMinOn_iff.mpr fun t ht => sum_le_sum fun i _ => ?_⟩
    exact mul_le_mul_of_nonneg_left ((hp i).2.2 _ (ht i)) (hw i).le
  intro g s hg hs a z U D R
  have hh := add_nonneg hg hs
  obtain ⟨i⟩ := ‹Nonempty ι›
  have reduce (b) (hb : b ∈ bounds K g s) : ∃ u ∈ U, R u ≤ loss c y w b :=
    reduce_bounds c y w hw hg hs (fun j => inf'_le _ (mem_univ j))
      (fun j => le_sup' _ (mem_univ j))
      ((inf'_le y (mem_univ i)).trans (le_sup' y (mem_univ i))) (c i).pos hb
  refine ⟨?_, ?_, cumulative_image K a z (g + s), convex_problems c y w hw g s a z⟩
  · let l := fun k : Fin K => k.val * (g + s)
    have hb : (l, fun k => l k + s) ∈ bounds K g s := by
      refine ⟨fun _ => le_rfl, fun j k hjk => ?_⟩
      have hle : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast (show j.val + 1 ≤ k.val from hjk)
      change l j + s + g ≤ l k
      unfold l
      linarith only [mul_le_mul_of_nonneg_right hle hh]
    obtain ⟨u, hu, _⟩ := reduce _ hb
    apply (compact_cuts K a z _ hh).exists_isMinOn ⟨u, hu⟩
    apply Continuous.continuousOn
    unfold R loss intervals
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (((continuous_const.max (((continuous_apply _).add
      continuous_const).sub continuous_const)).pow 2).add
      ((continuous_const.max (continuous_const.sub (continuous_apply _))).pow 2))
  · intro u hu hmin
    refine ⟨⟨fun j => ?_, fun j k hjk => ?_⟩, isMinOn_iff.mpr fun b hb => ?_⟩
    · simpa [intervals, add_assoc] using hu.2.2 j
    · exact add_le_add_left (cuts_mono hh hu (Fin.succ_le_castSucc_iff.mpr hjk)) g
    · obtain ⟨v, hv, hle⟩ := reduce b hb
      exact (isMinOn_iff.mp hmin v hv).trans hle

end Biology.OptimalScaling

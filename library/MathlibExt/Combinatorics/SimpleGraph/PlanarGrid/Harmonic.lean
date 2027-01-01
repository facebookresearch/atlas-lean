/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.Transitions
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive averaging weights on a triangulated drawing

At a surrounded vertex of a finite drawing in general position,
each incident direction participates in a positive linear dependence
on three directions.
Adding the dependences gives weights positive on all neighbors.

For a finite framed saturated drawing the original heights give a
maximum principle for any new system of weights with this same support.
It determines harmonic functions by their three boundary values.
-/

@[expose] public noncomputable section

namespace SimpleGraph.PlanarGrid

open Set Filter Topology

open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn
open Finset

section Weights

variable {V : Type*} {G : SimpleGraph V} {p : V → Point} {v a : V}

private theorem triangle [Finite V] (hs : Surround p G v) (h : General p) (ha : G.Adj v a) :
    ∃ b c, G.Adj v b ∧ G.Adj v c ∧
      0 < turn (p v) (p a) (p b) ∧ 0 < turn (p v) (p b) (p c) ∧ 0 < turn (p v) (p c) (p a) := by
  let r (x) := p x - p v
  obtain ⟨w, hw, hp⟩ := hs (r a) (sub_ne_zero.mpr (h.inj.ne ha.ne.symm))
  obtain ⟨b, ⟨hb, ab⟩, hm⟩ := (extremes (fun b => G.Adj v b ∧ 0 < det2 (r a) (r b))
    r (r a) ⟨w, hw, hp⟩ fun _ e => e.2).2
  obtain ⟨c, hc, bc⟩ := hs (r b) (sub_ne_zero.mpr (h.inj.ne hb.ne.symm))
  have ne : a ≠ c := by
    rintro rfl
    change 0 < det2 (r b) (r a) at bc
    rw [flip, neg_pos] at bc
    exact bc.not_ge ab.le
  refine ⟨b, c, hb, hc, ab, bc, (h.compare ha hc ne).resolve_left ?_⟩
  exact fun ac => hm c ⟨hc, ac⟩ bc

variable [Fintype V]

private theorem contribution (hs : Surround p G v) (h : General p) (a : V) :
    ∃ w : V → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, ¬G.Adj v i → w i = 0) ∧
      (G.Adj v a → 0 < w a) ∧
      ∑ i, w i * ((p i).1 - (p v).1) = 0 ∧ ∑ i, w i * ((p i).2 - (p v).2) = 0 := by
  classical
  by_cases ha : G.Adj v a
  · obtain ⟨b, c, hb, hc, ab, bc, ca⟩ := triangle hs h ha
    let l := turn (p v) (p b) (p c)
    let m := turn (p v) (p c) (p a)
    let n := turn (p v) (p a) (p b)
    let w (i) := (if i = a then l else 0) + (if i = b then m else 0) +
      (if i = c then n else 0)
    have eq (f : V → ℝ) : ∑ i, w i * f i = l * f a + m * f b + n * f c := by
      simp [w, add_mul, sum_add_distrib, ite_mul]
    have pos (i x : V) (t : ℝ) (ht : 0 < t) : 0 ≤ if i = x then t else 0 := by
      split <;> simp [ht.le]
    refine ⟨w, fun i => add_nonneg (add_nonneg (pos i a l bc) (pos i b m ca))
      (pos i c n ab), fun i hi => ?_, fun _ => ?_, ?_, ?_⟩
    · simp [w, show i ≠ a from fun e => hi (e.symm ▸ ha),
        show i ≠ b from fun e => hi (e.symm ▸ hb), show i ≠ c from fun e => hi (e.symm ▸ hc)]
    · unfold w
      rw [ite_eq_left rfl]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg bc (pos a b m ca)) (pos a c n ab)
    · rw [eq (fun i => (p i).1 - (p v).1)]
      unfold l m n turn
      ring
    rw [eq (fun i => (p i).2 - (p v).2)]
    unfold l m n turn
    ring
  exact ⟨fun _ => 0, by simp [ha]⟩

/-- At a surrounded vertex of a finite drawing in general position,
both coordinate differences sum to zero with the same weights, positive
on the neighbors and zero elsewhere. -/
theorem Surround.weights (hs : Surround p G v) (h : General p) :
    ∃ w : V → ℝ, (∀ i, G.Adj v i → 0 < w i) ∧ (∀ i, ¬G.Adj v i → w i = 0) ∧
      ∑ i, w i * ((p i).1 - (p v).1) = 0 ∧ ∑ i, w i * ((p i).2 - (p v).2) = 0 := by
  choose w hw hz hp hx hy using contribution hs h
  refine ⟨fun i => ∑ a, w a i, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · exact sum_pos' (fun a _ => hw a i) ⟨i, mem_univ _, hp i hi⟩
  · exact sum_eq_zero fun a _ => hz a i hi
  · simp only [sum_mul]
    rw [sum_comm]
    exact sum_eq_zero fun a _ => hx a
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_eq_zero fun a _ => hy a

end Weights

variable {V : Type*} {G : SimpleGraph (WithFrame V)} {p q : WithFrame V → Point}
  {w : V → WithFrame V → ℝ} {f g : WithFrame V → ℝ}

/-- Directed weights from the interior labels, strictly positive on edges
and zero elsewhere. -/
structure Supported (G : SimpleGraph (WithFrame V)) (w : V → WithFrame V → ℝ) : Prop where
  /-- Strict positivity on each outgoing edge. -/
  pos : ∀ v i, G.Adj (.inl v) i → 0 < w v i
  /-- Nonneighbors receive zero weight. -/
  zero : ∀ v i, ¬ G.Adj (.inl v) i → w v i = 0

variable [Fintype V]

/-- The weighted sum of differences vanishes at each interior label. -/
def Harmonic (w : V → WithFrame V → ℝ) (f : WithFrame V → ℝ) : Prop :=
  ∀ v, ∑ i, w v i * (f i - f (.inl v)) = 0

/-- Both coordinates are harmonic with respect to the same weights. -/
def Balanced (w : V → WithFrame V → ℝ) (p : WithFrame V → Point) : Prop :=
  Harmonic w (fun i => (p i).1) ∧ Harmonic w (fun i => (p i).2)

/-- A finite saturated framed drawing is balanced for directed weights
positive on edges and zero elsewhere. -/
theorem Framed.weights (hp : Framed p) (hs : Saturated p G) :
    ∃ w, Supported G w ∧ Balanced w p := by
  choose w hw hz hx hy using fun v => (hp.surround hs v).weights hs.toGeneral
  exact ⟨w, ⟨hw, hz⟩, hx, hy⟩

/-- An affine combination of the coordinates of a balanced finite
placement is harmonic for the given weights. -/
theorem Balanced.affine (hb : Balanced w p) (r s t : ℝ) :
    Harmonic w (fun i => r + s * (p i).1 + t * (p i).2) := by
  intro v
  calc
    _ = s * (∑ i, w v i * ((p i).1 - (p (.inl v)).1)) +
        t * ∑ i, w v i * ((p i).2 - (p (.inl v)).2) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hb.1 v, hb.2 v, mul_zero, mul_zero, add_zero]

/-- Subtracting two harmonic functions on the same finite weighted graph
preserves the averaging equations. -/
theorem Harmonic.sub (hf : Harmonic w f) (hg : Harmonic w g) :
    Harmonic w (fun i => f i - g i) := by
  intro v
  apply Eq.trans _ (congrArg₂ (· - ·) (hf v) (hg v) |>.trans (sub_self _))
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- On a finite graph with supported weights, if a harmonic function
attains a local maximum at an interior label, all its neighbors have
the same value as that label. -/
theorem Harmonic.plateau (hf : Harmonic w f) (hw : Supported G w) (v : V)
    (hm : ∀ i, G.Adj (.inl v) i → f i ≤ f (.inl v)) :
    ∀ i, G.Adj (.inl v) i → f i = f (.inl v) := by
  have he : ∀ i ∈ Finset.univ, w v i * (f i - f (.inl v)) ≤ 0 := by
    intro i _
    by_cases hi : G.Adj (.inl v) i
    · exact mul_nonpos_of_nonneg_of_nonpos (hw.pos v i hi).le (sub_nonpos.mpr (hm i hi))
    rw [hw.zero v i hi, zero_mul]
  intro i hi
  have hz := (sum_eq_zero_iff_of_nonpos he).mp (hf v) i (mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hw.pos v i hi).ne')

/-- For a finite graph with a saturated framed drawing, every harmonic
function for weights positive precisely on edges and zero elsewhere
attains its maximum at a corner. -/
theorem Harmonic.maximum (hf : Harmonic w f) (hw : Supported G w)
    (hp : Framed p) (hs : Saturated p G) : ∃ i, ∀ x, f x ≤ f (.inr i) := by
  classical
  obtain ⟨x, _, hx⟩ := univ.exists_max_image f ⟨.inr 0, mem_univ _⟩
  let s := univ.filter fun i => f i = f x
  obtain ⟨y, hy, hm⟩ := s.exists_max_image (fun i => (p i).2)
    ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have he := (mem_filter.mp hy).2
  have hk (i) := (hx i (mem_univ _)).trans_eq he.symm
  rcases y with v | i
  · obtain ⟨u, hu, ht⟩ := hp.surround hs v (1,0) (by simp)
    have eq := hf.plateau hw v (fun i _ => hk i) u hu
    have hl := hm u (mem_filter.mpr ⟨mem_univ _, eq.trans he⟩)
    exact (hl.not_gt (by simpa [det2, sub_pos] using ht)).elim
  exact ⟨i, hk⟩

/-- On a finite graph with a saturated framed drawing and supported
weights, harmonic functions agreeing at the three corners agree everywhere. -/
theorem Harmonic.ext_boundary (hf : Harmonic w f) (hg : Harmonic w g) (hw : Supported G w)
    (hp : Framed p) (hs : Saturated p G) (he : ∀ i, f (.inr i) = g (.inr i)) : f = g := by
  obtain ⟨i, hi⟩ := (hf.sub hg).maximum hw hp hs
  obtain ⟨j, hj⟩ := (hg.sub hf).maximum hw hp hs
  funext x
  apply le_antisymm
  · simpa [he, sub_nonpos] using hi x
  simpa [he, sub_nonpos] using hj x

/-- For a finite graph admitting a saturated framed drawing, every function
harmonic for supported weights is affine in the coordinates of any placement
balanced for those weights with the prescribed corner positions. -/
theorem Harmonic.affine (hf : Harmonic w f) (hw : Supported G w) (hp : Framed p)
    (hs : Saturated p G) (hq : Balanced w q) (hc : ∀ i, q (.inr i) = corner i) :
    ∃ r s t : ℝ, ∀ i, f i = r + s * (q i).1 + t * (q i).2 := by
  let r := f (.inr 0)
  let s := f (.inr 1) - r
  let t := f (.inr 2) - r
  refine ⟨r, s, t, congrFun (hf.ext_boundary (hq.affine r s t) hw hp hs ?_)⟩
  intro i
  fin_cases i <;> norm_num [hc, corner, r, s, t]

/-- A harmonic function is determined to be zero by vanishing at any
three distinct labels. -/
def Rigid (w : V → WithFrame V → ℝ) : Prop :=
  ∀ ⦃a b c⦄, a ≠ b → a ≠ c → b ≠ c → ∀ f, Harmonic w f → f a = 0 → f b = 0 →
    f c = 0 → f = 0

/-- Weights supported on a finite saturated framed drawing and balancing
it are rigid. -/
theorem Balanced.rigid (hb : Balanced w p) (hw : Supported G w) (hp : Framed p)
    (hs : Saturated p G) : Rigid w := by
  intro a b c ab ac bc f hf ha hb' hc
  obtain ⟨r, s, t, e⟩ := hf.affine hw hp hs hb hp.fixed
  rw [e] at ha hb' hc
  funext i
  rw [e, Pi.zero_apply]
  apply (mul_eq_zero.mp _).resolve_left (hs.pos ab ac bc)
  linear_combination (norm := skip) turn (p b) (p c) (p i) * ha + turn (p c) (p a) (p i) * hb' +
    turn (p a) (p b) (p i) * hc
  unfold turn
  ring

private theorem line_zero (hb : Balanced w q) (hr : Rigid w)
    (hc : ∀ i, q (.inr i) = corner i) {a b c : WithFrame V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (he : turn (q a) (q b) (q c) = 0) : q a = q b := by
  let f (i) := turn (q a) (q b) (q i)
  have hf : Harmonic w f := by
    convert hb.affine ((q a).1 * (q b).2 - (q a).2 * (q b).1) ((q a).2 - (q b).2)
      ((q b).1 - (q a).1) using 1
    funext i
    unfold f turn
    ring
  have hz := hr ab ac bc f hf (by simp [f, turn]) (by simp [f, turn, mul_comm]) he
  have e (i) := congrFun hz (.inr i)
  have h0 := e 0
  have h1 := e 1
  have h2 := e 2
  norm_num [f, turn, hc, corner] at h0 h1 h2
  exact Prod.ext (by linarith) (by linarith)

/-- A finite balanced placement for rigid weights with the standard
corner positions is in general position. -/
theorem Rigid.general (hr : Rigid w) (hb : Balanced w q)
    (hc : ∀ i, q (.inr i) = corner i) : General q := by
  have h (a b c : WithFrame V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      turn (q a) (q b) (q c) ≠ 0 := by
    intro e
    have h₁ := line_zero hb hr hc ab ac bc e
    rw [turn_rot] at e
    have h₂ := line_zero hb hr hc bc ab.symm ac.symm e
    let f (i) := -(q a).1 + 1 * (q i).1 + 0 * (q i).2
    have hf := hr ab ac bc f (hb.affine _ _ _) (by simp [f])
      (by simp [f, h₁]) (by simp [f, h₁, h₂])
    have i := congrFun hf (.inr 0)
    have j := congrFun hf (.inr 1)
    norm_num [f, hc, corner] at i j
    linarith
  refine ⟨fun a b e => ?_, fun _ _ _ => h _ _ _⟩
  by_contra ab
  obtain ⟨c, ac, bc⟩ := WithFrame.third a b
  exact h a b c ab ac bc (by simp [turn, e])

/-- Given a finite saturated framed drawing and supported weights, any
balanced placement in general position with the prescribed corner
positions sends every original label strictly inside the triangle. -/
theorem Balanced.framed (hb : Balanced w q) (hw : Supported G w) (hp : Framed p)
    (hs : Saturated p G) (hg : General q) (hc : ∀ i, q (.inr i) = corner i) : Framed q := by
  refine ⟨hc, fun v => ?_⟩
  have pos (i j : Fin 3) (ne : i ≠ j) (H : Harmonic w (fun a =>
      -turn (corner i) (corner j) (q a)))
      (h : ∀ k, 0 ≤ turn (corner i) (corner j) (corner k)) :
      0 < turn (corner i) (corner j) (q (.inl v)) := by
    obtain ⟨k, hk⟩ := H.maximum hw hp hs
    have le := hk (.inl v)
    rw [hc, neg_le_neg_iff] at le
    refine lt_of_le_of_ne ((h k).trans le) ?_
    rw [← hc, ← hc]
    exact (hg.pos (fun e => ne (Sum.inr.inj e)) (by simp) (by simp)).symm
  have a := pos 0 1 (by decide) (by
    convert hb.affine 0 0 (-1) using 1
    funext i; norm_num [turn, corner]) (by intro k; fin_cases k <;> norm_num [turn, corner])
  have b := pos 1 2 (by decide) (by
    convert hb.affine (-1) 1 1 using 1
    funext i; norm_num [turn, corner]; ring) (by intro k; fin_cases k <;> norm_num [turn, corner])
  have c := pos 2 0 (by decide) (by
    convert hb.affine 0 (-1) 0 using 1
    funext i; norm_num [turn, corner]) (by intro k; fin_cases k <;> norm_num [turn, corner])
  norm_num [turn, corner] at a b c
  exact ⟨by linarith, by linarith, by linarith⟩

/-- At any original vertex of a finite graph with a saturated framed drawing,
the neighbors still surround the vertex in a balanced placement in general
position for supported weights. -/
theorem Balanced.surround (hb : Balanced w q) (hw : Supported G w) (hp : Framed p)
    (hs : Saturated p G) (hg : General q) (v : V) : Surround q G (.inl v) := by
  intro d hd
  by_contra! hn
  have hh : Harmonic w (height q d) := by
    convert hb.affine 0 (-d.2) d.1 using 1
    funext i; simp [height, det2]; ring
  have hz (a) (ha : G.Adj (.inl v) a) : det2 d (q a - q (.inl v)) = 0 := by
    have he := hh.plateau hw v
      (fun i hi => le_of_not_gt fun ht => (hn i hi).not_gt (height_lt.mp ht)) a ha
    simp [height, det2] at he ⊢
    linarith
  obtain ⟨a, ha, _⟩ := hp.surround hs v (1,0) (by simp)
  obtain ⟨b, h, _⟩ := ((hp.surround hs v).incident hs ha).1
  have hh' := resolve (hg.pos ha.ne h.snd.ne (h.close hs).ne) d
  unfold left right at hh'
  rw [flip _ d, hz a ha, hz b h.snd, neg_zero, zero_div, zero_smul, zero_add, zero_smul] at hh'
  exact hd hh'.symm

end SimpleGraph.PlanarGrid

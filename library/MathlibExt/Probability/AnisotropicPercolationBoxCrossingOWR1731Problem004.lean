/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import MathlibExt.Dynamics.Ergodic.KingmanSigned.AE
import MathlibExt.Probability.Percolation.RSWBoxCrossingLower
import MathlibExt.Probability.Percolation.Universality.STTTransport
import MathlibExt.Probability.CorrelationInequalities.FKG
import MathlibExt.Probability.CorrelationInequalities.InhomogeneousBK
import Mathlib.Data.ZMod.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Box crossings for critical anisotropic bond percolation

We start from `rsw_box_crossing_lower` at parameter `1/2`. For `a < 1/2`, choose `q` so that
`(1/2, q, a)` is critical on the triangular lattice, with the entries giving the east,
northeast and north probabilities. We pass from the square to this triangle, interchange
the axes, then pass from the triangle `(a, q, 1/2)` to the square `(a, 1-a)`.

In each comparison the interface between the square and triangular regions moves by one
row at a time. Regrouping independent spokes gives the two product laws. In the reverse
direction a first arrival sometimes keeps its height; in the forward direction the expected
exponential cost of a path grows more slowly than the cost of reaching the moving top.
These estimates give long horizontal crossings and a shorter vertical crossing. The latter
can be extended by stacking overlapping copies and using positive association.

Only the arrays of edge variables are periodic. Walks have integer coordinates throughout,
and the final projection uses periods larger than the two dimensions of the rectangle.
-/

namespace MathlibExt.Probability.AnisotropicPercolationBoxCrossingOWR1731Problem004Wanted

@[expose] public section

/-!
Source: J. E. Björnberg, in Arbeitsgemeinschaft: Percolation, Oberwolfach Reports 4 (2007), no. 48,
pp. 2828-2829, DOI 10.4171/OWR/2007/48. UnsolvedMath record UM-30000859 (`OWR-1731-004`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A crossing event of the box `[0, a] × [0, b]` depends only on the box's edges, so its probability is
the finite sum of the product weights of the box configurations with a crossing. The answer is
stated as the box-crossing property for rectangles: for every `k ≥ 1`, `P(H(k n, n))` is bounded
below uniformly in `n ≥ 1`; this gives the a priori square bound (`k = 1`) and the extension bound
unconditionally. The follow-up "is there a class of shapes for which both properties hold" is not
formalized.
-/

/-- The edges of the box `[0, a] × [0, b]` of the square lattice: horizontal edges
`(x, y)–(x + 1, y)` indexed by `Fin a × Fin (b + 1)` and vertical edges `(x, y)–(x, y + 1)`
indexed by `Fin (a + 1) × Fin b`. -/
abbrev BoxEdge (a b : ℕ) : Type := (Fin a × Fin (b + 1)) ⊕ (Fin (a + 1) × Fin b)

/-- The graph on the box's vertices `Fin (a + 1) × Fin (b + 1)` formed by the open edges of the
configuration `ω`. -/
def openGraph (a b : ℕ) (ω : BoxEdge a b → Bool) : SimpleGraph (Fin (a + 1) × Fin (b + 1)) :=
  SimpleGraph.fromRel fun u v =>
    (∃ e : Fin a × Fin (b + 1),
      ω (Sum.inl e) = true ∧ u = (e.1.castSucc, e.2) ∧ v = (e.1.succ, e.2)) ∨
    (∃ e : Fin (a + 1) × Fin b,
      ω (Sum.inr e) = true ∧ u = (e.1, e.2.castSucc) ∧ v = (e.1, e.2.succ))

/-- `H(a, b)`: an open path inside the box joins its left side `x = 0` to its right side
`x = a`. -/
def HasHorizontalCrossing (a b : ℕ) (ω : BoxEdge a b → Bool) : Prop :=
  ∃ y y' : Fin (b + 1), (openGraph a b ω).Reachable (0, y) (Fin.last a, y')

/-- For `ph` and `pv` in `[0, 1]`, the probability of the configuration when horizontal and
vertical edges are independently open with respective probabilities `ph` and `pv`. For other
parameters this product is an algebraic weight. -/
noncomputable def configurationWeight (ph pv : ℝ) {a b : ℕ} (ω : BoxEdge a b → Bool) : ℝ :=
  ∏ e : BoxEdge a b, match e with
    | Sum.inl h => if ω (Sum.inl h) then ph else 1 - ph
    | Sum.inr v => if ω (Sum.inr v) then pv else 1 - pv

open Classical in
/-- The total weight of the box configurations with an open horizontal crossing. For `ph` and
`pv` in `[0, 1]` this is the crossing probability `P(H(a, b))` in anisotropic bond percolation.
For other parameters it is an algebraic weight. -/
noncomputable def horizontalCrossingProbability (ph pv : ℝ) (a b : ℕ) : ℝ :=
  ∑ ω : BoxEdge a b → Bool, if HasHorizontalCrossing a b ω then configurationWeight ph pv ω else 0

/-- Björnberg's question (Oberwolfach Arbeitsgemeinschaft Percolation, 2007), answered: in critical
anisotropic bond percolation on `ℤ²` (`p_h + p_v = 1`, `0 < p_h < 1`) the RSW bounds hold for
rectangles: for every `k ≥ 1` the crossing probabilities `P(H(k n, n))` are bounded below by a
positive constant uniformly in `n ≥ 1` (`k = 1` is the a priori bound for squares). -/
def anisotropicBoxCrossing : Prop :=
  ∀ ph : ℝ, 0 < ph → ph < 1 → ∀ k : ℕ, 1 ≤ k → ∃ δ : ℝ, 0 < δ ∧
    ∀ n : ℕ, 1 ≤ n → δ ≤ horizontalCrossingProbability ph (1 - ph) (k * n) n

end

open Finset StatMech.Universality
noncomputable section

/-! ## The local coupling -/

structure Params where
  p : ℝ
  q : ℝ
  r : ℝ
  hp : p ∈ Set.Ioo (0 : ℝ) 1
  hq : q ∈ Set.Ioo (0 : ℝ) 1
  hr : r ∈ Set.Ioo (0 : ℝ) 1
  crit : IsCriticalTri p q r

abbrev T := LocalConfig

def triCode (z : T) : T := (triAB z, triAC z, triBC z)
def starCode (w : T) : T := (starAB w, starAC w, starBC w)

lemma code_iff (z w : T) : triCode z = starCode w ↔ MatchesPattern z w := by
  simp [triCode, starCode, MatchesPattern]

namespace Params

variable (P : Params)

def tri := localWeight P.p P.q P.r
def star := localWeight (1 - P.p) (1 - P.q) (1 - P.r)

def mass (c : T) := ∑ z, if triCode z = c then P.tri z else 0

lemma mass_eq (c : T) : P.mass c = ∑ w, if starCode w = c then P.star w else 0 := by
  obtain ⟨ha, hs, hab, hac, hbc⟩ := starTriangle_connectivity _ _ _ P.crit
  rcases c with ⟨_ | _, _ | _, _ | _⟩
  · simpa [mass, tri, star, triCode, starCode, triProb, starProb, triPatSep, starPatSep,
      and_assoc, and_comm, and_left_comm] using hs
  · simpa [mass, tri, star, triCode, starCode, triProb, starProb, triPatBC, starPatBC,
      and_assoc, and_comm, and_left_comm] using hbc
  · simpa [mass, tri, star, triCode, starCode, triProb, starProb, triPatAC, starPatAC,
      and_assoc, and_comm, and_left_comm] using hac
  · have h : ∀ z, triCode z ≠ (false, true, true) ∧ starCode z ≠ (false, true, true) := by
      decide
    simp [mass, fun z => (h z).1, fun z => (h z).2]
  · simpa [mass, tri, star, triCode, starCode, triProb, starProb, triPatAB, starPatAB,
      and_assoc, and_comm, and_left_comm] using hab
  · have h : ∀ z, triCode z ≠ (true, false, true) ∧ starCode z ≠ (true, false, true) := by
      decide
    simp [mass, fun z => (h z).1, fun z => (h z).2]
  · have h : ∀ z, triCode z ≠ (true, true, false) ∧ starCode z ≠ (true, true, false) := by
      decide
    simp [mass, fun z => (h z).1, fun z => (h z).2]
  · simpa [mass, tri, star, triCode, starCode, triProb, starProb, triPatABC, starPatABC,
      and_assoc, and_comm, and_left_comm] using ha

lemma lw_pos {a b c : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (z : T) : 0 < localWeight a b c z := by
  have f {x : ℝ} (h : x ∈ Set.Ioo (0 : ℝ) 1) (v : Bool) : 0 < edgeWeight x v := by
    cases v
    · exact sub_pos.mpr h.2
    · exact h.1
  exact mul_pos (mul_pos (f ha _) (f hb _)) (f hc _)

lemma tri_pos (z : T) : 0 < P.tri z := lw_pos P.hp P.hq P.hr z

lemma star_pos (w : T) : 0 < P.star w := by
  have f {x : ℝ} (h : x ∈ Set.Ioo (0 : ℝ) 1) : 1 - x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr h.2, sub_lt_self _ h.1⟩
  exact lw_pos (f P.hp) (f P.hq) (f P.hr) w

lemma mass_pos (w : T) : 0 < P.mass (starCode w) := by
  rw [mass_eq]
  exact sum_pos' (fun z _ => ite_nonneg (P.star_pos z).le le_rfl)
    ⟨w, mem_univ _, by simpa using P.star_pos w⟩

lemma mass_le (w : T) : P.mass (starCode w) ≤ 1 := by
  refine le_trans (b := ∑ z, P.tri z) (sum_le_sum fun z _ => ?_) (sum_localWeight _ _ _).le
  split
  · exact le_rfl
  · exact (P.tri_pos z).le

def cond (w z : T) := (if triCode z = starCode w then P.tri z else 0) / P.mass (starCode w)

lemma cond_nonneg (w z : T) : 0 ≤ P.cond w z :=
  div_nonneg (ite_nonneg (P.tri_pos z).le le_rfl) (P.mass_pos w).le

lemma cond_sum (w : T) : ∑ z, P.cond w z = 1 := by
  unfold cond
  rw [← sum_div]
  exact div_self (P.mass_pos w).ne'

lemma cond_match {w z : T} (h : P.cond w z ≠ 0) : MatchesPattern z w := by
  apply (code_iff _ _).mp
  by_contra he
  simp [cond, he] at h

lemma marginal (z : T) : ∑ w, P.star w * P.cond w z = P.tri z := by
  have hp : 0 < P.mass (triCode z) :=
    sum_pos' (fun x _ => ite_nonneg (P.tri_pos x).le le_rfl)
      ⟨z, mem_univ _, by simpa using P.tri_pos z⟩
  calc
    _ = (∑ w, if starCode w = triCode z then P.star w else 0) * (P.tri z / P.mass (triCode z)) := by
      rw [sum_mul]
      refine sum_congr rfl fun w _ => ?_
      by_cases e : starCode w = triCode z <;> simp [cond, e, Ne.symm]
    _ = _ := by rw [← mass_eq, mul_div_cancel₀ _ hp.ne']

-- The lower side can be used without a detour whenever all three bonds are open.
lemma direct (w : T) (hb : w.2.1) (hc : w.2.2) :
    P.p * P.q * P.r ≤ ∑ z, if z.1 then P.cond w z else 0 := by
  by_cases h : w.1 = true
  · refine le_trans ?_ (single_le_sum (f := fun t : T => if t.1 then P.cond w t else 0)
      (fun t _ => ite_nonneg (P.cond_nonneg w t) le_rfl) (mem_univ (true, true, true)))
    have e : triCode (true, true, true) = starCode w := by
      simp [starCode, starAB, starAC, starBC, hb, hc, h]; rfl
    rw [ite_eq_left rfl, cond, ite_eq_left e]
    exact le_div_self (P.tri_pos (true, true, true)).le (P.mass_pos _) (P.mass_le _)
  · have he : ∀ t, P.cond w t ≠ 0 → t.1 = true := by
      intro t ht
      have := P.cond_match ht
      simp [MatchesPattern, starAB, starAC, starBC, hb, hc, h, triAB, triAC, triBC] at this
      grind
    rw [sum_congr rfl (g := P.cond w) (fun t _ => by split <;> first | rfl | grind), cond_sum]
    exact (mul_le_of_le_one_right (mul_pos P.hp.1 P.hq.1).le P.hr.2.le).trans
      ((mul_le_of_le_one_right P.hp.1.le P.hq.2.le).trans P.hp.2.le)

end Params

/-! ## Independent arrays and coordinate permutations -/

section

variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]

def wt (p : I → A → ℝ) (x : I → A) := ∏ i, p i (x i)

def avg (p : I → A → ℝ) (f : (I → A) → ℝ) := ∑ x, wt p x * f x

omit [DecidableEq I] [Fintype A] in
lemma wt_nonneg {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) (x : I → A) : 0 ≤ wt p x :=
  prod_nonneg fun i _ => hp i _

lemma wt_sum {p : I → A → ℝ} (hp : ∀ i, ∑ a, p i a = 1) : ∑ x, wt p x = 1 := by
  simp only [wt, ← Fintype.prod_sum p, hp, prod_const_one]

lemma avg_const {p : I → A → ℝ} (hp : ∀ i, ∑ a, p i a = 1) (c : ℝ) :
    avg p (fun _ => c) = c := by rw [avg, ← sum_mul, wt_sum hp, one_mul]

lemma avg_mono {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {f g : (I → A) → ℝ}
    (h : ∀ x, wt p x ≠ 0 → f x ≤ g x) : avg p f ≤ avg p g := by
  apply sum_le_sum
  intro x _
  by_cases hx : wt p x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (h x hx) (wt_nonneg hp x)

lemma avg_coord {p : I → A → ℝ} (hp : ∀ i, ∑ a, p i a = 1) (i : I) (f : A → ℝ) :
    avg p (fun x => f (x i)) = ∑ a, p i a * f a := by
  let q (j : I) a := p j a * (if i = j then f a else 1)
  calc
    _ = ∑ x : I → A, ∏ j, q j (x j) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [wt, q, prod_mul_distrib, Fintype.prod_ite_eq]
    _ = _ := by
      rw [← Fintype.prod_sum q, Fintype.prod_eq_single i]
      · simp [q]
      · intro j hj
        simp [q, Ne.symm hj, hp]

lemma avg_bind (p : I → A → ℝ) (k : I → A → B → ℝ) (q : I → B → ℝ)
    (h : ∀ i b, ∑ a, p i a * k i a b = q i b) (f : (I → B) → ℝ) :
    avg p (fun x => avg (fun i => k i (x i)) f) = avg q f := by
  simp only [avg, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul]
  simp only [wt, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => p i a * k i a (y i))]
  simp only [h]

-- A product law is unchanged when each of its three fields is permuted separately,
-- as long as that field's parameters are preserved.
def regroup (a b c : Equiv.Perm I) : Equiv.Perm (I → T) where
  toFun w i := ((w (a i)).1, (w (b i)).2.1, (w (c i)).2.2)
  invFun w i := ((w (a.symm i)).1, (w (b.symm i)).2.1, (w (c.symm i)).2.2)
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

lemma avg_regroup (p : ℝ) (q r : I → ℝ) (a b c : Equiv.Perm I)
    (hb : ∀ i, q (b i) = q i) (hc : ∀ i, r (c i) = r i) (f : (I → T) → ℝ) :
    avg (fun i => localWeight p (q i) (r i)) (fun w => f (regroup a b c w)) =
    avg (fun i => localWeight p (q i) (r i)) f := by
  refine Fintype.sum_equiv (regroup a b c) _ _ fun w => ?_
  have h1 := Equiv.prod_comp a (fun i => edgeWeight p (w i).1)
  have h2 := Equiv.prod_comp b (fun i => edgeWeight (q i) (w i).2.1)
  have h3 := Equiv.prod_comp c (fun i => edgeWeight (r i) (w i).2.2)
  simp only [hb] at h2
  simp only [hc] at h3
  simp only [wt, localWeight, prod_mul_distrib, regroup, Equiv.coe_fn_mk, h1, h2, h3]

end

abbrev V := ℤ × ℤ
abbrev Board (N : ℕ) := ZMod (N + 1) × ZMod (N + 1)
abbrev Field (N : ℕ) := Board N → T
abbrev Bonds := V → T

variable {N : ℕ}

-- The window moves down one row at each step. Its lower edge starts at row n.
def atRow (N n t : ℕ) (v : V) : Board N := (v.1, ((v.2 + (n : ℤ) - (t : ℤ) : ℤ) : ZMod (N + 1)))

namespace Params

variable (P : Params)

def diag (n : ℕ) (i : Board N) := if n < i.2.val then P.q else 0
def vert (n : ℕ) (i : Board N) := if n < i.2.val then P.r else 1 - P.p

def bonds (n : ℕ) (i : Board N) := localWeight P.p (P.diag n i) (P.vert n i)

def spokes (n : ℕ) (i : Board N) :=
  localWeight (1 - P.p) (1 - P.diag n i) (1 - P.vert n i)

def kernel (n : ℕ) (i : Board N) (w z : T) :=
  if n < i.2.val then P.cond w z else if (w.2.2, false, w.1) = z then (1 : ℝ) else 0

lemma knonneg (n : ℕ) (i : Board N) (w z : T) : 0 ≤ P.kernel n i w z := by
  unfold kernel
  split
  · exact P.cond_nonneg _ _
  · split <;> norm_num

lemma ksum (n : ℕ) (i : Board N) (w : T) : ∑ z, P.kernel n i w z = 1 := by
  by_cases hi : n < i.2.val <;> simp [kernel, hi, cond_sum]

lemma snonneg (n : ℕ) (i : Board N) (w : T) : 0 ≤ P.spokes n i w := by
  by_cases hi : n < i.2.val
  · simpa [spokes, diag, vert, hi, star] using (P.star_pos w).le
  · have h0 := P.hp.1
    have h1 := sub_pos.mpr P.hp.2
    rcases w with ⟨_ | _, _ | _, _ | _⟩ <;>
      simp only [spokes, localWeight, diag, vert, hi, ↓reduceIte, edgeWeight_true,
        edgeWeight_false, sub_zero, sub_sub_cancel, sub_self] <;> positivity

lemma local_marginal (n : ℕ) (i : Board N) (z : T) :
    ∑ w, P.spokes n i w * P.kernel n i w z = P.bonds n i z := by
  by_cases hi : n < i.2.val
  · simpa [spokes, kernel, bonds, diag, vert, hi, star, tri] using P.marginal z
  · rcases z with ⟨_ | _, _ | _, _ | _⟩ <;>
      simp [spokes, kernel, bonds, diag, vert, hi, Fintype.sum_prod_type,
        localWeight, mul_comm]

def roll (N : ℕ) : Equiv.Perm (Field N) :=
  regroup (Equiv.addRight (0, 1)) (Equiv.refl _) (Equiv.addRight (-1, 0))

def offset (N : ℕ) : Equiv.Perm (Field N) :=
  regroup (Equiv.addRight (1, 1)) (Equiv.addRight (1, 0)) (Equiv.refl _)

lemma roll_law (n : ℕ) (f : Field N → ℝ) :
    avg (P.spokes n) (fun w => f (roll N w)) = avg (P.spokes n) f := by
  apply avg_regroup
  · intro i; rfl
  · intro i; simp [vert]

lemma offset_law (n : ℕ) (f : Field N → ℝ) :
    avg (P.bonds n) (fun z => f (offset N z)) = avg (P.bonds n) f := by
  apply avg_regroup
  · intro i; simp [diag]
  · intro i; rfl

-- Conditional on the common spokes, use separate triangle samples for the two graphs.
def given (n : ℕ) (w : Field N) (i : Board N) := P.kernel n i (w i)

lemma old_law (n : ℕ) (f : Field N → ℝ) :
    avg (P.spokes n) (fun w => avg (P.given n w) f) = avg (P.bonds n) f :=
  avg_bind _ _ _ (P.local_marginal n) f

lemma new_law (n : ℕ) (f : Field N → ℝ) :
    avg (P.spokes n) (fun w => avg (P.given n (roll N w)) (fun z => f (offset N z))) =
    avg (P.bonds n) f := by
  rw [P.roll_law n (fun w => avg (P.given n w) (fun z => f (offset N z))), old_law, offset_law]

end Params

/-! ## Walks and their transport across one layer -/

inductive Edge (o : Bonds) : V → V → Prop
  | east {x y : ℤ} : (o (x,y)).1 → Edge o (x,y) (x+1,y)
  | north {x y : ℤ} : (o (x,y)).2.2 → Edge o (x,y) (x,y+1)
  | diag {x y : ℤ} : (o (x,y)).2.1 → Edge o (x,y) (x+1,y+1)

def Adj (o : Bonds) (a b : V) := Edge o a b ∨ Edge o b a

inductive Path (o : Bonds) (S : V → Prop) (a : V) : V → Prop
  | nil : S a → Path o S a a
  | snoc {b c} : Path o S a b → Adj o b c → S c → Path o S a c

variable {o c w : Bonds} {S U : V → Prop} {a b : V} {t n : ℕ}

namespace Path

lemma start (h : Path o S a b) : S a := by induction h <;> assumption
lemma stop (h : Path o S a b) : S b := by cases h <;> assumption

lemma trans {d : V} (h : Path o S a b) (g : Path o S b d) : Path o S a d := by
  induction g with
  | nil => exact h
  | snoc _ e hd ih => exact ih.snoc e hd

lemma symm (h : Path o S a b) : Path o S b a := by
  induction h with
  | nil ha => exact .nil ha
  | snoc p e hd ih => exact ((nil hd).snoc (Or.symm e) p.stop).trans ih

lemma mono (h : Path o S a b) (f : ∀ v, S v → U v) : Path o U a b := by
  induction h with
  | nil ha => exact .nil (f _ ha)
  | snoc _ e hd ih => exact ih.snoc e (f _ hd)

lemma lift (h : Path o S a b) (F : V → V → Prop)
    (same : ∀ v, S v → ∀ x y, F v x → F v y → Path c U x y)
    (move : ∀ v u, S v → S u → Edge o v u → ∃ z, F v z ∧ F u z ∨
      ∃ r, F v z ∧ F u r ∧ Path c U z r) (hne : a ≠ b) :
    ∃ x y, F a x ∧ F b y ∧ Path c U x y := by
  induction h with
  | nil => exact (hne rfl).elim
  | @snoc v u p e hu ih =>
    have aux i j (hi : S i) (hj : S j) (he : Edge o i j) :
        ∃ x y, F i x ∧ F j y ∧ Path c U x y := by
      obtain ⟨z, ⟨f,g⟩ | ⟨r,f,g,q⟩⟩ := move i j hi hj he
      · exact ⟨z,z,f,g,same i hi z z f f⟩
      · exact ⟨z,r,f,g,q⟩
    have step : ∃ x y, F v x ∧ F u y ∧ Path c U x y := by
      rcases e with e | e
      · exact aux _ _ p.stop hu e
      obtain ⟨x,y,f,g,q⟩ := aux _ _ hu p.stop e
      exact ⟨y,x,g,f,q.symm⟩
    by_cases hv : a = v
    · rwa [hv]
    obtain ⟨x,y,f,g,q⟩ := ih hv
    obtain ⟨z,r,l,k,s⟩ := step
    exact ⟨x,r,f,k,(q.trans (same v p.stop y z g l)).trans s⟩

end Path

lemma Edge.path (e : Edge o a b) (ha : S a) (hb : S b) : Path o S a b :=
  (Path.nil ha).snoc (.inl e) hb

-- For a cell indexed by (x,y), the old triangle has apex (x,y-1) and base
-- (x,y), (x+1,y). The new triangle has apex (x,y+1) and base (x,y), (x-1,y).
-- Its three spokes therefore come from three different old centers.
def around (w : Bonds) (x y : ℤ) : T :=
  ((w (x,y+1)).1, (w (x,y)).2.1, (w (x-1,y)).2.2)

def lower (o : Bonds) (x y : ℤ) : T := ((o (x,y)).1, (o (x,y-1)).2.1, (o (x,y-1)).2.2)
def upper (c : Bonds) (x y : ℤ) : T := ((c (x-1,y)).1, (c (x-1,y)).2.1, (c (x,y)).2.2)

structure Coupled (t n : ℕ) (o c w : Bonds) : Prop where
  base : ∀ (x y : ℤ), 0 ≤ y → y ≤ t → (o (x,y)).1 = (c (x,y)).1
  below : ∀ (x y : ℤ), 0 ≤ y → y < t → (o (x,y)).2 = (c (x,y)).2 ∧ (o (x,y)).2.1 = false
  seam : ∀ x, (c (x,t)).2.2 = (w (x,t+1)).1 ∧ (c (x,t)).2.1 = false
  old : ∀ x y, (t : ℤ) < y → y ≤ n → MatchesPattern (lower o x y) (w (x,y))
  new : ∀ x y, (t : ℤ) < y → y ≤ n → MatchesPattern (upper c x y) (around w x y)

def see (n t : ℕ) (z : Field N) (v : V) : T :=
  ((z (atRow N n t v)).1, (z (atRow N n t (v.1, v.2+1))).2)

lemma atRow_val (hN : 2 * n + 2 ≤ N) (ht : t ≤ n) (x y : ℤ) (hy : 0 ≤ y) (hn : y ≤ n + 1) :
    (atRow N n t (x,y)).2.val = (y + n - t).toNat := by
  have h : y + n - t = ((y + n - t).toNat : ℤ) := by omega
  unfold atRow
  change ((↑(y + n - t : ℤ) : ZMod (N+1))).val = _
  conv_lhs => rw [h, Int.cast_natCast]
  exact ZMod.val_natCast_of_lt (by omega)

lemma see_offset (n t : ℕ) (z : Field N) (x y : ℤ) :
    see n (t+1) (Params.offset N z) (x,y) =
      ((z (atRow N n t (x+1,y))).1, (z (atRow N n t (x+1,y))).2.1,
        (z (atRow N n t (x,y))).2.2) := by
  simp [see, Params.offset, regroup, atRow, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

lemma atRow_roll (n t : ℕ) (v : Field N) (x y : ℤ) :
    Params.roll N v (atRow N n t (x,y)) = around (v ∘ atRow N n t) x y := by
  simp [Params.roll, regroup, atRow, around, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

lemma Params.compatible (P : Params) (hN : 2 * n + 2 ≤ N) (ht : t < n) (v z u : Field N)
    (hz : wt (P.given n v) z ≠ 0) (hu : wt (P.given n (Params.roll N v)) u ≠ 0) :
    Coupled t n (see n t z) (see n (t+1) (Params.offset N u)) (v ∘ atRow N n t) := by
  have aux (v z : Field N) (h : wt (P.given n v) z ≠ 0) (x y : ℤ) (hy : 0 ≤ y) (hn : y ≤ n + 1) :
      let i := atRow N n t (x,y)
      if (t : ℤ) < y then MatchesPattern (z i) (v i) else z i = ((v i).2.2, false, (v i).1) := by
    let i := atRow N n t (x,y)
    have e : P.kernel n i (v i) (z i) ≠ 0 := (prod_ne_zero_iff.mp h) i (mem_univ i)
    have f : n < i.2.val ↔ (t : ℤ) < y := by
      dsimp [i]; rw [atRow_val hN ht.le x y hy hn]; omega
    simp only [kernel, f] at e
    split
    · exact P.cond_match (by simpa [i, *] using e)
    · grind
  have lo x y hy (hl : y ≤ (t : ℤ)) := aux v z hz x y hy (by omega)
  have hi x y hy (hl : y ≤ (t : ℤ)) := aux (Params.roll N v) u hu x y hy (by omega)
  constructor
  · intro x y hy hl
    have a := lo x y hy hl
    have b := hi (x+1) y hy hl
    simp only [not_lt.mpr hl, ↓reduceIte] at a
    simp only [not_lt.mpr hl, ↓reduceIte, atRow_roll, around, add_sub_cancel_right,
      Function.comp_apply] at b
    rw [see_offset]
    simp [see, a, b]
  · intro x y hy hl
    have a := lo x (y+1) (by omega) (by omega)
    have b := hi x y hy hl.le
    have d := hi (x+1) y hy hl.le
    simp only [show ¬(t : ℤ) < y+1 by omega, ↓reduceIte] at a
    simp only [not_lt.mpr hl.le, ↓reduceIte, atRow_roll, around, Function.comp_apply] at b d
    rw [see_offset]
    simp [see, a, b, d]
  · intro x
    have b := hi x t (by omega) le_rfl
    have d := hi (x+1) t (by omega) le_rfl
    simp only [lt_self_iff_false, ↓reduceIte, atRow_roll, around, Function.comp_apply] at b d
    rw [see_offset]
    simp [b, d]
  · intro x y hy hn
    simpa [lower, see, hy] using aux v z hz x y (by omega) (by omega)
  · intro x y hy hn
    simpa [upper, see_offset, hy, atRow_roll] using
      aux (Params.roll N v) u hu x y (by omega) (by omega)

-- A used spoke ends at a retained corner. On the forward step the upper corner need
-- only be included when used, or when the lower side needs a two-edge detour.
def Port (U : V → Prop) (s : T) (A B C v : V) : Prop :=
  U v ∧ ((s.1 ∧ v = A) ∨ (s.2.1 ∧ v = B) ∨ (s.2.2 ∧ v = C))

lemma port_path {s z : T} {A B C : V} (match' : MatchesPattern z s)
    (hb : U B) (hc : U C) (ha : s.2.1 → s.2.2 → z.1 = false → U A)
    (ab : z.2.2 → U A → Path c U A B) (ac : z.2.1 → U A → Path c U A C)
    (bc : z.1 → Path c U B C) (p : Port U s A B C a) (q : Port U s A B C b) : Path c U a b := by
  obtain ⟨e,f,g⟩ := match'
  have e' (i : s.1) (j : s.2.1) (u : U A) : Path c U A B := by
    have h : triAB z := e.trans (by simp [starAB, i, j])
    simp only [triAB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h,k⟩
    · exact ab h u
    · exact (ac k u).trans (bc h).symm
  have f' (i : s.1) (j : s.2.2) (u : U A) : Path c U A C := by
    have h : triAC z := f.trans (by simp [starAC, i, j])
    simp only [triAC, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h,k⟩
    · exact ac h u
    · exact (ab k u).trans (bc h)
  have g' (i : s.2.1) (j : s.2.2) : Path c U B C := by
    have h : triBC z := g.trans (by simp [starBC, i, j])
    cases k : z.1 with
    | true => exact bc k
    | false =>
      simp only [triBC, k, Bool.false_or, Bool.and_eq_true] at h
      exact (ab h.2 (ha i j k)).symm.trans (ac h.1 (ha i j k))
  rcases p with ⟨hu, ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩⟩ <;>
    rcases q with ⟨hv, ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩⟩
  · exact .nil hu
  · exact e' i j hu
  · exact f' i j hu
  · exact (e' j i hv).symm
  · exact .nil hb
  · exact g' i j
  · exact (f' j i hv).symm
  · exact (g' j i).symm
  · exact .nil hc

lemma ab_on {z s : T} (h : MatchesPattern z s) (e : z.2.2) : s.1 ∧ s.2.1 :=
  Bool.and_eq_true _ _ |>.mp (h.1.symm.trans (by simp [triAB, e]))
lemma ac_on {z s : T} (h : MatchesPattern z s) (e : z.2.1) : s.1 ∧ s.2.2 :=
  Bool.and_eq_true _ _ |>.mp (h.2.1.symm.trans (by simp [triAC, e]))
lemma bc_on {z s : T} (h : MatchesPattern z s) (e : z.1) : s.2.1 ∧ s.2.2 :=
  Bool.and_eq_true _ _ |>.mp (h.2.2.symm.trans (by simp [triBC, e]))

def forward (t : ℕ) (w : Bonds) (U : V → Prop) (a b : V) :=
  if a.2 ≤ t then b = a else
    Port U (around w a.1 a.2) (a.1,a.2+1) a (a.1-1,a.2) b

def backward (t : ℕ) (w : Bonds) (U : V → Prop) (a b : V) :=
  if a.2 ≤ t then b = a else
    Port U (w a) (a.1,a.2-1) a (a.1+1,a.2) b

def detour (w c : Bonds) (v : V) : Prop :=
  (w v).2.1 ∧ (w (v.1-1,v.2)).2.2 ∧ (c (v.1-1,v.2)).1 = false

lemma Coupled.fwd (h : Coupled t n o c w) (p : Path o S a b) (hne : a ≠ b)
    (hs : ∀ v, S v → 0 ≤ v.2 ∧ v.2 ≤ n)
    (hu : ∀ v, S v → U v ∧ U (v.1 - 1, v.2) ∧
      ((t : ℤ) < v.2 → detour w c v → U (v.1, v.2 + 1))) :
    ∃ x y, forward t w U a x ∧ forward t w U b y ∧ Path c U x y := by
  apply p.lift _ _ _ hne
  · rintro ⟨x,y⟩ hv z r f g
    obtain ⟨ub, uc, ua⟩ := hu _ hv
    by_cases hy : y ≤ t
    · simp only [forward, hy, ↓reduceIte] at f g
      subst z r; exact .nil ub
    simp only [forward, hy, ↓reduceIte] at f g
    refine port_path (h.new x y (by omega) (hs _ hv).2) ub uc
      (fun i j k => ua (by omega) ⟨i,j,k⟩) ?_ ?_ ?_ f g
    · exact fun e ha => ((Edge.north e).path ub ha).symm
    · intro e ha
      exact ((show Edge c (x-1,y) (x,y+1) by simpa using
        (Edge.diag (o := c) (x := x-1) (y := y) e)).path uc ha).symm
    · intro e
      exact ((show Edge c (x-1,y) (x,y) by simpa using
        (Edge.east (o := c) (x := x-1) (y := y) e)).path uc ub).symm
  · intro v u hv hu' e
    obtain ⟨h0,hn⟩ := hs _ hv
    obtain ⟨us,ul,_⟩ := hu _ hv
    have ur := (hu _ hu').1
    have hn' := (hs _ hu').2
    cases e with
    | @east x y e =>
      by_cases hy : y ≤ t
      · have f : (c (x,y)).1 := (h.base x y h0 hy).symm.trans e
        refine ⟨(x,y), .inr ⟨(x+1,y), ?_, ?_, (Edge.east f).path us ur⟩⟩
        all_goals simp [forward, hy]
      obtain ⟨i,j⟩ := bc_on (h.old x y (by omega) hn) e
      refine ⟨(x,y), .inl ⟨?_, ?_⟩⟩
      · simp [forward, hy, Port, around, us, i]
      · simp [forward, hy, Port, around, us, j]
    | @north x y e =>
      by_cases hy : y < t
      · have f : (c (x,y)).2.2 := (congrArg Prod.snd (h.below x y h0 hy).1).symm.trans e
        refine ⟨(x,y), .inr ⟨(x,y+1), ?_, ?_, (Edge.north f).path us ur⟩⟩
        all_goals simp [forward, hy.le, show y+1 ≤ (t : ℤ) by omega]
      have hyt : (t : ℤ) < y+1 := by omega
      obtain ⟨i,j⟩ := ab_on (h.old x _ hyt hn') (by simpa [lower] using e)
      by_cases l : y = (t : ℤ)
      · subst y
        refine ⟨(x,t), .inr ⟨(x,t+1), ?_, ?_, (Edge.north ((h.seam x).1.trans i)).path us ur⟩⟩
        · simp [forward]
        · simp [forward, not_le.mpr hyt, Port, around, ur, j]
      refine ⟨(x,y+1), .inl ⟨?_, ?_⟩⟩
      · simp [forward, show ¬y ≤ (t : ℤ) by omega, Port, around, ur, i]
      · simp [forward, not_le.mpr hyt, Port, around, ur, j]
    | @diag x y e =>
      have hy : t ≤ y := le_of_not_gt fun l =>
        Bool.false_ne_true ((h.below x y h0 l).2.symm.trans e)
      have hyt : (t : ℤ) < y+1 := by omega
      obtain ⟨i,j⟩ := ac_on (h.old x _ hyt hn') (by simpa [lower] using e)
      have ua : U (x,y+1) := by simpa using (hu _ hu').2.1
      by_cases l : y = (t : ℤ)
      · subst y
        refine ⟨(x,t), .inr ⟨(x,t+1), ?_, ?_, (Edge.north ((h.seam x).1.trans i)).path us ua⟩⟩
        · simp [forward]
        · simp [forward, not_le.mpr hyt, Port, around, ua, j]
      refine ⟨(x,y+1), .inl ⟨?_, ?_⟩⟩
      · simp [forward, show ¬y ≤ (t : ℤ) by omega, Port, around, ua, i]
      · simp [forward, not_le.mpr hyt, Port, around, ua, j]

lemma Coupled.back (h : Coupled t n o c w) (p : Path c S a b) (hne : a ≠ b)
    (hs : ∀ v, S v → 0 ≤ v.2 ∧ v.2 ≤ n)
    (hu : ∀ v, S v → U v ∧ U (v.1 + 1, v.2) ∧ ((t : ℤ) < v.2 → U (v.1, v.2 - 1))) :
    ∃ x y, backward t w U a x ∧ backward t w U b y ∧ Path o U x y := by
  refine p.lift _ ?_ ?_ hne
  · rintro ⟨x,y⟩ hv z r f g
    obtain ⟨ub, uc, ua⟩ := hu _ hv
    by_cases hy : y ≤ t
    · simp only [backward, hy, ↓reduceIte] at f g
      subst z r; exact .nil ub
    simp only [backward, hy, ↓reduceIte] at f g
    refine port_path (h.old x y (by omega) (hs _ hv).2) ub uc
      (fun _ _ _ => ua (by omega)) ?_ ?_ ?_ f g
    · intro e ha
      exact (show Edge o (x,y-1) (x,y) by simpa using
        (Edge.north (o := o) (x := x) (y := y-1) e)).path ha ub
    · intro e ha
      exact (show Edge o (x,y-1) (x+1,y) by simpa using
        (Edge.diag (o := o) (x := x) (y := y-1) e)).path ha uc
    · exact fun e => (Edge.east e).path ub uc
  · intro v u hv hu' e
    obtain ⟨h0,hn⟩ := hs _ hv
    obtain ⟨us,ul,_⟩ := hu _ hv
    have ur := (hu _ hu').1
    cases e with
    | @east x y e =>
      by_cases hy : y ≤ t
      · have f : (o (x,y)).1 := (h.base x y h0 hy).trans e
        refine ⟨(x,y), .inr ⟨(x+1,y), ?_, ?_, (Edge.east f).path us ur⟩⟩
        all_goals simp [backward, hy]
      obtain ⟨i,j⟩ := bc_on (h.new (x+1) y (by omega) hn) (by simpa [upper] using e)
      simp only [around, add_sub_cancel_right] at i j
      refine ⟨(x+1,y), .inl ⟨?_, ?_⟩⟩
      · simp [backward, hy, Port, ur, j]
      · simp [backward, hy, Port, ur, i]
    | @north x y e =>
      by_cases hy : y < t
      · have f : (o (x,y)).2.2 := (congrArg Prod.snd (h.below x y h0 hy).1).trans e
        refine ⟨(x,y), .inr ⟨(x,y+1), ?_, ?_, (Edge.north f).path us ur⟩⟩
        · simp [backward, hy.le]
        · simp [backward, show y+1 ≤ (t : ℤ) by omega]
      have hyt : (t : ℤ) < y+1 := by omega
      refine ⟨(x,y), .inl ?_⟩
      by_cases l : y = (t : ℤ)
      · subst y
        have i := (h.seam x).1.symm.trans e
        simp [backward, not_le.mpr hyt, us, Port, i]
      obtain ⟨i,j⟩ := ab_on (h.new x y (by omega) hn) e
      simp only [around] at i j
      simp [backward, show ¬y ≤ (t : ℤ) by omega, not_le.mpr hyt, Port, us, i, j]
    | @diag x y e =>
      have hy : (t : ℤ) < y := by
        rcases lt_trichotomy y (t : ℤ) with l | rfl | l
        · obtain ⟨f,g⟩ := h.below x y h0 l
          exact (Bool.false_ne_true (g.symm.trans ((congrArg Prod.fst f).trans e))).elim
        · exact (Bool.false_ne_true ((h.seam x).2.symm.trans e)).elim
        · exact l
      obtain ⟨i,j⟩ := ac_on (h.new (x+1) y hy hn) (by simpa [upper] using e)
      simp only [around, add_sub_cancel_right] at i j
      refine ⟨(x+1,y), .inl ?_⟩
      simp [backward, not_le.mpr hy, show ¬y+1 ≤ (t : ℤ) by omega, Port, ul, i, j]

lemma fwd_bounds (h : forward t w U a b) :
    b.1 ≤ a.1 ∧ a.1 ≤ b.1 + 1 ∧ a.2 ≤ b.2 ∧ (a.2 = 0 → b.2 = 0) := by
  unfold forward at h
  split at h
  · subst b; omega
  rcases h.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

lemma back_bounds (h : backward t w U a b) :
    a.1 ≤ b.1 ∧ b.1 ≤ a.1 + 1 ∧ a.2 ≤ b.2 + 1 ∧ (a.2 = 0 → b.2 = 0) := by
  unfold backward at h
  split at h
  · subst b; omega
  rcases h.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

/-! ## A uniform gain from resampling one unexamined cell -/

open Classical in
def ind (p : Prop) : ℝ := if p then 1 else 0

@[simp] lemma ind_yes {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
@[simp] lemma ind_no {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind, h]
lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_yes hp, ind_yes (h hp)]
  · rw [ind_no hp]; exact ind_nonneg _

section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

lemma avg_add (p : I → A → ℝ) (f g : (I → A) → ℝ) :
    avg p (fun x => f x + g x) = avg p f + avg p g := by simp [avg, mul_add, sum_add_distrib]
lemma avg_sub (p : I → A → ℝ) (f g : (I → A) → ℝ) :
    avg p (fun x => f x - g x) = avg p f - avg p g := by simp [avg, mul_sub, sum_sub_distrib]
lemma avg_mul (p : I → A → ℝ) (c : ℝ) (f : (I → A) → ℝ) :
    avg p (fun x => c * f x) = c * avg p f := by simp [avg, mul_sum, mul_left_comm]

-- The chosen site can be recovered after forcing the prescribed value. Record the
-- displaced value as an extra coordinate to get an injection preserving weight.
lemma resample {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    (E : (I → A) → Prop) (pick : (I → A) → I) (z : A) (c : ℝ)
    (mass : ∀ x, E x → p (pick x) z = c)
    (keep : ∀ x, E x → let y := Function.update x (pick x) z; E y ∧ pick y = pick x) :
    c * avg p (fun x => ind (E x)) ≤
      avg p (fun y => ind (E y ∧ y (pick y) = z)) := by
  classical
  let f (x : I → A) := (Function.update x (pick x) z, x (pick x))
  let g (u : (I → A) × A) := wt p u.1 * ind (E u.1 ∧ u.1 (pick u.1) = z) * p (pick u.1) u.2
  have hinj : Set.InjOn f (↑(univ.filter E) : Set (I → A)) := by
    have h (x : I → A) (e : E x) : Function.update (f x).1 (pick (f x).1) (f x).2 = x := by
      simp only [f, (keep x e).2, Function.update_idem, Function.update_eq_self]
    intro x hx y hy he
    have h1 := h x (mem_filter.mp hx).2
    rw [he, h y (mem_filter.mp hy).2] at h1
    exact h1.symm
  calc
    _ = ∑ x ∈ univ.filter E, c * wt p x := by simp [avg, ind, sum_filter, mul_sum]
    _ = ∑ u ∈ (univ.filter E).image f, g u := by
      rw [sum_image hinj]
      refine sum_congr rfl fun x hx => ?_
      have e := (mem_filter.mp hx).2
      obtain ⟨hy,hi⟩ := keep x e
      simp only [g, f, hi, Function.update_self, hy, and_self, ind_yes, mul_one]
      rw [← mass x e]
      unfold wt
      rw [← prod_erase_mul _ _ (mem_univ (pick x)),
        ← prod_erase_mul _ (fun i => p i (Function.update x (pick x) z i)) (mem_univ (pick x))]
      have he : (∏ i ∈ univ.erase (pick x), p i (Function.update x (pick x) z i)) =
          ∏ i ∈ univ.erase (pick x), p i (x i) := by
        refine prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (mem_erase.mp hi).1]
      rw [he, Function.update_self]; ring
    _ ≤ ∑ u, g u := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ =>
      mul_nonneg (mul_nonneg (wt_nonneg hp _) (ind_nonneg _)) (hp _ _)
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [g, ← mul_sum, hs, mul_one, avg]

end

-- We erase all outgoing edges from the arrival level before choosing a witness.
def closed : T := (false, false, false)
def cut (h : ℕ) (o : Bonds) (v : V) := if 0 ≤ v.2 ∧ v.2 < h then o v else closed

def window (n k : ℕ) (v : V) : Prop :=
  -(k : ℤ) ≤ v.1 ∧ v.1 ≤ (n : ℤ) + k ∧ 0 ≤ v.2 ∧ v.2 ≤ n

lemma Path.weaken (p : Path o S a b) (e : ∀ x y, Edge o x y → Edge c x y) : Path c S a b := by
  induction p with
  | nil ha => exact .nil ha
  | snoc _ k hu ih => exact ih.snoc (Or.imp (e _ _) (e _ _) k) hu

lemma cut_edge (h : ℕ) (x y : V) (e : Edge (cut h o) x y) : Edge o x y := by
  by_cases f : 0 ≤ x.2 ∧ x.2 < h
  · have k : cut h o x = o x := ite_eq_left f
    cases e with
    | east j => exact .east (by rwa [← k])
    | north j => exact .north (by rwa [← k])
    | diag j => exact .diag (by rwa [← k])
  · have k : cut h o x = closed := ite_eq_right f
    cases e <;> simp_all only [closed, Bool.false_eq_true]

lemma Path.first (p : Path o S a b) (ha : a.2 = 0) (hs : ∀ v, S v → 0 ≤ v.2)
    (h : ℕ) (hb : (h : ℤ) ≤ b.2) : ∃ d : V, d.2 = (h : ℤ) ∧ Path (cut h o) S a d := by
  suffices r : (b.2 < h ∧ Path (cut h o) (fun v => S v ∧ v.2 < h) a b) ∨
      ∃ d : V, d.2 = (h : ℤ) ∧ Path (cut h o) (fun v => S v ∧ v.2 ≤ h) a d by
    obtain ⟨d,hd,q⟩ := r.resolve_left (fun g => (not_lt.mpr hb) g.1)
    exact ⟨d,hd,q.mono fun _ g => g.1⟩
  clear hb
  have keep {u v : V} (hu : S u) (h' : u.2 < h) (e : Edge o u v) : Edge (cut h o) u v := by
    have k : cut h o u = o u := ite_eq_left ⟨hs _ hu, h'⟩
    cases e with
    | east j => exact .east (by rwa [k])
    | north j => exact .north (by rwa [k])
    | diag j => exact .diag (by rwa [k])
  induction p with
  | nil h₀ =>
    by_cases hh : a.2 < h
    · exact .inl ⟨hh, .nil ⟨h₀,hh⟩⟩
    · exact .inr ⟨a, by omega, .nil ⟨h₀,by omega⟩⟩
  | @snoc x y p e hy ih =>
    rcases ih with ⟨hx,q⟩ | l
    · by_cases l : y.2 < h
      · exact .inl ⟨l, q.snoc (Or.imp (keep p.stop hx) (keep hy l) e) ⟨hy,l⟩⟩
      have he : Edge o x y := e.resolve_right fun er => by cases er <;> omega
      have hy' : y.2 = h := by cases he <;> omega
      exact .inr ⟨y,hy',(q.mono fun _ g => ⟨g.1, g.2.le⟩).snoc
        (.inl (keep p.stop hx he)) ⟨hy,hy'.le⟩⟩
    · exact .inr l

variable {k : ℕ}

def hit (n k h : ℕ) (o : Bonds) (b : V) : Prop :=
  b.2 = h ∧ ∃ a : V, a.2 = 0 ∧ Path o (window n k) a b

open Classical in
def height (n k : ℕ) (o : Bonds) : ℕ := Nat.findGreatest (fun h => ∃ b, hit n k h o b) n

def chosen (n k : ℕ) (o : Bonds) :=
  Classical.epsilon (hit n k (height n k o) (cut (height n k o) o))

lemma height_le (n k : ℕ) (o : Bonds) : height n k o ≤ n := by
  classical
  exact Nat.findGreatest_le _

lemma le_height {m : ℕ} (h : hit n k m o b) : m ≤ height n k o := by
  classical
  obtain ⟨e,a,ha,p⟩ := h
  have := p.stop.2.2.2
  exact Nat.le_findGreatest (by omega) ⟨b,e,a,ha,p⟩

lemma chosen_hit (n k : ℕ) (o : Bonds) : hit n k (height n k o) (cut (height n k o) o)
    (chosen n k o) := by
  classical
  have h0 : hit n k 0 o (0,0) :=
    ⟨rfl, (0,0), rfl, .nil (by unfold window; dsimp; omega)⟩
  obtain ⟨b,e,a,ha,p⟩ : ∃ b, hit n k (height n k o) o b :=
    Nat.findGreatest_spec (P := fun h => ∃ b, hit n k h o b) (Nat.zero_le n) ⟨_,h0⟩
  obtain ⟨d,hd,q⟩ := p.first ha (fun _ h => h.2.2.1) (height n k o) e.ge
  exact Classical.epsilon_spec ⟨d,hd,a,ha,q⟩

lemma chosen_real (n k : ℕ) (o : Bonds) : hit n k (height n k o) o (chosen n k o) := by
  obtain ⟨e,a,ha,p⟩ := chosen_hit n k o
  exact ⟨e,a,ha,p.weaken (cut_edge _)⟩

lemma chosen_stable (e : ∀ x y, Edge c x y → Edge o x y)
    (f : cut (height n k o) c = cut (height n k o) o) :
    height n k c = height n k o ∧ chosen n k c = chosen n k o := by
  have hh : height n k c = height n k o := by
    apply le_antisymm
    · obtain ⟨d,a,ha,p⟩ := chosen_real n k c
      exact le_height (b := chosen n k c) ⟨d,a,ha,p.weaken e⟩
    · have h := chosen_hit n k o
      rw [← f] at h
      obtain ⟨d,a,ha,p⟩ := h
      exact le_height (b := chosen n k o) ⟨d,a,ha,p.weaken (cut_edge _)⟩
  exact ⟨hh, by unfold chosen; rw [hh, f]⟩

abbrev shifted (n t : ℕ) (u : Field N) := see n (t+1) (Params.offset N u)
def site (n k t : ℕ) (u : Field N) := atRow N n t (chosen n k (shifted n t u))

lemma chosen_row (hN : 2 * n + 2 ≤ N) (ht : t < n) (u : Field N) :
    (site n k t u).2.val = height n k (shifted n t u) + n - t := by
  have h := (chosen_real n k (shifted n t u)).1
  have := height_le n k (shifted n t u)
  unfold site
  generalize chosen n k (shifted n t u) = a at *
  rcases a with ⟨x,y⟩
  rw [atRow_val hN ht.le _ _ (by omega) (by omega)]
  omega

lemma force_keep (hN : 2 * n + 2 ≤ N) (ht : t < n) (u : Field N) :
    let v := Function.update u (site n k t u) closed
    height n k (shifted n t v) = height n k (shifted n t u) ∧ site n k t v = site n k t u := by
  let i := site n k t u
  let v := Function.update u i closed
  have point j : v j = closed ∨ v j = u j := by
    by_cases e : j = i <;> simp [v, e]
  have sub x y (e : Edge (shifted n t v) x y) : Edge (shifted n t u) x y := by
    cases e with
    | @east x y f =>
      apply Edge.east
      rw [shifted, see_offset] at f ⊢
      rcases point (atRow N n t (x+1,y)) with h | h <;>
        simp_all only [closed, Bool.false_eq_true]
    | @diag x y f =>
      apply Edge.diag
      rw [shifted, see_offset] at f ⊢
      rcases point (atRow N n t (x+1,y)) with h | h <;>
        simp_all only [closed, Bool.false_eq_true]
    | @north x y f =>
      apply Edge.north
      rw [shifted, see_offset] at f ⊢
      rcases point (atRow N n t (x,y)) with h | h <;>
        simp_all only [closed, Bool.false_eq_true]
  have eq : cut (height n k (shifted n t u)) (shifted n t v) =
      cut (height n k (shifted n t u)) (shifted n t u) := by
    funext ⟨x,y⟩
    unfold cut
    split
    · rename_i h
      have ne (a : ℤ) : atRow N n t (a,y) ≠ i := by
        intro he
        have f := congrArg (fun b : Board N => b.2.val) he
        have := height_le n k (shifted n t u)
        change (atRow N n t (a,y)).2.val = (site n k t u).2.val at f
        rw [atRow_val hN ht.le _ _ h.1 (by omega), chosen_row hN ht] at f
        omega
      simp [shifted, see_offset, v, ne]
    · rfl
  obtain ⟨a,b⟩ := chosen_stable sub eq
  exact ⟨a, congrArg (atRow N n t) b⟩

namespace Params

variable (P : Params)

def joint (n : ℕ) (i : Board N) (y : T × T) := P.spokes n i y.1 * P.kernel n i y.1 y.2

def mark : T × T := ((false, true, false), closed)

def gain := P.star mark.1 * P.cond mark.1 mark.2

lemma gain_pos : 0 < P.gain := by
  apply mul_pos (P.star_pos _)
  unfold cond
  rw [ite_eq_left (show triCode mark.2 = starCode mark.1 by decide)]
  exact div_pos (P.tri_pos _) (P.mass_pos _)

lemma pair_avg (n : ℕ) (f : Field N → Field N → ℝ) :
    avg (P.joint n) (fun a => f (fun i => (a i).1) (fun i => (a i).2)) =
    avg (P.spokes n) (fun w => avg (P.given n w) (f w)) := by
  unfold avg
  simp only [mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type (fun z : Field N × Field N =>
    wt (P.spokes n) z.1 * wt (P.given n z.1) z.2 * f z.1 z.2)]
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun x => ?_
  simp [wt, joint, given, prod_mul_distrib]

def good (n k t : ℕ) (w u : Field N) :=
  t < height n k (shifted n t u) ∧ (w (site n k t u), u (site n k t u)) = mark

lemma gain_le (hN : 2 * n + 2 ≤ N) (ht : t < n) (k : ℕ) :
    P.gain * avg (P.spokes n) (fun w : Field N => avg (P.given n w)
      (fun u => ind (t < height n k (shifted n t u)))) ≤
      avg (P.spokes n) (fun w : Field N => avg (P.given n w) (fun u => ind (good n k t w u))) := by
  let snd (x : Board N → T × T) : Field N := fun i => (x i).2
  have nn i (y : T × T) : 0 ≤ P.joint n (N := N) i y :=
    mul_nonneg (P.snonneg _ _ _) (P.knonneg _ _ _ _)
  have norm i : ∑ y, P.joint n (N := N) i y = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [joint, ← mul_sum, ksum, mul_one]
    exact sum_localWeight _ _ _
  rw [← pair_avg, ← pair_avg]
  refine resample nn norm (fun x => t < height n k (shifted n t (snd x)))
    (fun x => site n k t (snd x)) mark P.gain ?_ ?_
  · intro x he
    have l : n < (site n k t (snd x)).2.val := by rw [chosen_row hN ht]; omega
    simp [joint, spokes, diag, vert, l, gain, star, kernel]
  · intro x he
    have f : snd (Function.update x (site n k t (snd x)) mark) =
        Function.update (snd x) (site n k t (snd x)) closed := by
      funext j
      by_cases h : j = site n k t (snd x) <;> simp [snd, mark, h]
    dsimp only
    rw [f]
    obtain ⟨ha,hb⟩ := force_keep (k := k) hN ht (snd x)
    exact ⟨ha.symm ▸ he,hb⟩

-- The expected payoff gains the height of the layers already crossed, plus the
-- expected contribution of one successful resampling per remaining layer.
def pay (n k t : ℕ) (o : Bonds) :=
  if t ≤ height n k o then (height n k o : ℝ) - t + t * P.gain else 0

lemma pay_nonneg : 0 ≤ P.pay n k t o := by
  unfold pay
  split
  · rename_i h
    exact add_nonneg (sub_nonneg.mpr (by exact_mod_cast h))
      (mul_nonneg (by positivity) P.gain_pos.le)
  · exact le_rfl

lemma pay_bound (h : Coupled t n o c w) (E : Prop)
    (e : E → t < height n k c ∧ (w (chosen n k c)).2.1) :
    P.pay n k (t+1) c - P.gain * ind (t < height n k c) + ind E ≤ P.pay n (k+1) t o := by
  by_cases high : t < height n k c
  · obtain ⟨he,a,ha,p⟩ := chosen_real n k c
    have extend : ∀ v, window n k v → window n (k+1) v ∧
        window n (k+1) (v.1+1,v.2) ∧ ((t : ℤ) < v.2 → window n (k+1) (v.1,v.2-1)) := by
      simp only [window]; intros; omega
    obtain ⟨x,y,fx,fy,q⟩ := h.back p (by intro g; rw [g] at ha; omega) (fun _ j => j.2.2) extend
    have hx := (back_bounds fx).2.2.2 ha
    have hy := (back_bounds fy).2.2.1
    have hle : y.2 ≤ (height n (k+1) o : ℤ) := by
      have h0 := q.stop.2.2.1
      have f := le_height (n := n) (k := k+1) (m := y.2.toNat) (o := o) (b := y)
        ⟨by omega, x, hx, q⟩
      omega
    have h₁ : t ≤ height n (k+1) o := by omega
    have h₂ : t+1 ≤ height n k c := high
    rw [pay, ite_eq_left h₂, pay, ite_eq_left h₁, ind_yes high, Nat.cast_add, Nat.cast_one]
    by_cases hg : E
    · rw [ind_yes hg]
      obtain ⟨_,hb⟩ := e hg
      have h₃ : height n k c ≤ height n (k+1) o := by
        generalize chosen n k c = u at he p fy hb
        rcases u with ⟨i,j⟩
        have hj : (t : ℤ) < j := by omega
        simp only [backward, not_le.mpr hj, ↓reduceIte] at fy
        obtain ⟨ub,uc,ua⟩ := extend _ p.stop
        have r : Path o (window n (k+1)) y (i,j) := by
          refine port_path (h.old i j hj p.stop.2.2.2) ub uc (fun _ _ _ => ua hj) ?_ ?_
            (fun f => (Edge.east f).path ub uc) fy ⟨ub,.inr (.inl ⟨hb,rfl⟩)⟩
          · intro f l
            exact (show Edge o (i,j-1) (i,j) by simpa using
              (Edge.north (o := o) (x := i) (y := j-1) f)).path l ub
          · intro f l
            exact (show Edge o (i,j-1) (i+1,j) by simpa using
              (Edge.diag (o := o) (x := i) (y := j-1) f)).path l uc
        exact le_height (b := (i,j)) ⟨he, x, hx, q.trans r⟩
      linarith [show (height n k c : ℝ) ≤ height n (k+1) o by exact_mod_cast h₃]
    · rw [ind_no hg]
      have l : height n k c ≤ height n (k+1) o + 1 := by omega
      linarith [show (height n k c : ℝ) ≤ height n (k+1) o + 1 by exact_mod_cast l]
  · have l : ¬E := fun hg => high (e hg).1
    rw [pay, ite_eq_right (show ¬t+1 ≤ height n k c by omega), ind_no high, ind_no l,
      mul_zero, sub_zero, add_zero]
    exact P.pay_nonneg

-- All one-step comparisons use these same two finite marginals.
def expAt (N n t : ℕ) (f : Bonds → ℝ) :=
  avg (P.bonds n) (fun z : Field N => f (see n t z))

lemma inv_step (hN : 2 * n + 2 ≤ N) (ht : t < n) (k : ℕ) :
    P.expAt N n (t+1) (P.pay n k (t+1)) ≤ P.expAt N n t (P.pay n (k+1) t) := by
  let base (u : Field N) := P.pay n k (t+1) (shifted n t u) -
    P.gain * ind (t < height n k (shifted n t u))
  let bonus (w u : Field N) := base u + ind (good n k t w u)
  have b : P.expAt N n (t+1) (P.pay n k (t+1)) ≤
      avg (P.spokes n) (fun w : Field N => avg (P.given n w) (bonus w)) := by
    rw [expAt, ← offset_law, ← old_law]
    have h := P.gain_le hN ht k
    simp only [bonus, base, avg_add, avg_sub, avg_mul]
    unfold shifted at *
    linarith only [h]
  apply b.trans
  rw [← roll_law, expAt, ← old_law]
  apply avg_mono (P.snonneg n)
  intro v _
  rw [← avg_const (fun i => P.ksum n i (v i)) (avg (P.given n (roll N v)) _)]
  apply avg_mono (fun i => P.knonneg n i (v i))
  intro z hz
  rw [← avg_const (fun i => P.ksum n i (roll N v i)) (P.pay _ _ _ _)]
  apply avg_mono (fun i => P.knonneg n i (roll N v i))
  intro u hu
  apply P.pay_bound (P.compatible hN ht v z u hz hu)
  rintro ⟨he,hg⟩
  refine ⟨he, ?_⟩
  have f : (roll N v (site n k t u)).2.1 = true := congrArg (fun a => a.1.2.1) hg
  exact f

end Params

/-! ## Forward control of the exponential vertex cost -/

variable {L M : ℝ}

-- Only the vertices, not the visits of a walk, are charged.
def weight (L : ℝ) (v : V) := L ^ v.2.toNat
def cost (L : ℝ) (s : Finset V) := ∑ v ∈ s, weight L v

def extra (t : ℕ) (w c : Bonds) (v : V) := (t : ℤ) < v.2 ∧ detour w c v

open Classical in
def envelope (t : ℕ) (w c : Bonds) (s : Finset V) :=
  s ∪ s.image (fun v => (v.1 - 1, v.2)) ∪
    (s.filter (extra t w c)).image (fun v => (v.1, v.2 + 1))

lemma cost_le (hL : 1 < L) (s : Finset V) (hs : ∀ v ∈ s, 0 ≤ v.2) :
    cost L (envelope t w c s) ≤ 2 * cost L s +
      ∑ v ∈ s, ind (extra t w c v) * (L * weight L v) := by
  classical
  have h0 := zero_lt_one.trans hL
  have nn (v : V) : 0 ≤ weight L v := pow_nonneg h0.le _
  have union (a b : Finset V) : cost L (a ∪ b) ≤ cost L a + cost L b :=
    (le_add_of_nonneg_right (sum_nonneg (s := a ∩ b) fun v _ => nn v)).trans_eq
      sum_union_inter
  unfold envelope
  apply (union _ _).trans
  refine add_le_add ((union _ _).trans ?_) ?_
  · rw [two_mul]
    exact add_le_add le_rfl (sum_image_le_of_nonneg fun v _ => nn v)
  · apply (sum_image_le_of_nonneg fun v _ => nn v).trans
    rw [sum_filter]
    refine sum_le_sum fun v hv => ?_
    have f : (v.2 + 1).toNat = v.2.toNat + 1 := by have := hs v hv; omega
    simp [weight, ind, f, pow_succ', ite_mul]

namespace Params

variable (P : Params)

def d := P.p * P.q * P.r
lemma d_pos : 0 < P.d := mul_pos (mul_pos P.hp.1 P.hq.1) P.hr.1
lemma d_le : P.d ≤ 1 :=
  (mul_le_of_le_one_right (mul_pos P.hp.1 P.hq.1).le P.hr.2.le).trans
    ((mul_le_of_le_one_right P.hp.1.le P.hq.2.le).trans P.hp.2.le)

lemma extra_le (hN : 2 * n + 2 ≤ N) (ht : t < n) (v : Field N) (a : V)
    (ha : 0 ≤ a.2 ∧ a.2 ≤ n) :
    avg (P.given n (roll N v)) (fun u =>
      ind (extra t (v ∘ atRow N n t) (shifted n t u) a)) ≤ 1 - P.d := by
  rcases a with ⟨x,y⟩
  let i := atRow N n t (x,y)
  by_cases h : (t : ℤ) < y ∧ (v i).2.1 ∧ (v (atRow N n t (x-1,y))).2.2
  · have g : n < i.2.val := by
      unfold i; rw [atRow_val hN ht.le _ _ ha.1 (by omega)]; omega
    have b : (roll N v i).2.1 := h.2.1
    have l : (roll N v i).2.2 := by
      rw [show i = atRow N n t (x,y) from rfl, atRow_roll]
      exact h.2.2
    have e (u : Field N) : ind (extra t (v ∘ atRow N n t) (shifted n t u) (x,y)) =
        1 - (if (u i).1 then (1 : ℝ) else 0) := by
      simp only [extra, detour, shifted, see_offset, sub_add_cancel, Function.comp_apply]
      change ind ((t : ℤ) < y ∧ (v i).2.1 ∧ (v (atRow N n t (x-1,y))).2.2 ∧
        (u i).1 = false) = _
      cases (u i).1 <;> simp [ind, h.1, h.2.1, h.2.2]
    simp only [e, avg_sub]
    rw [avg_const (p := P.given n (roll N v)) (fun j => P.ksum n j (roll N v j)),
      avg_coord (p := P.given n (roll N v)) (fun j => P.ksum n j (roll N v j)) i
      (fun z : T => if z.1 then 1 else 0)]
    apply sub_le_sub_left
    simpa [given, kernel, g, d] using P.direct (roll N v i) b l
  · have e (u : Field N) : ¬ extra t (v ∘ atRow N n t) (shifted n t u) (x,y) :=
      fun f => h ⟨f.1,f.2.1,f.2.2.1⟩
    simp only [fun u => ind_no (e u)]
    rw [avg_const (p := P.given n (roll N v)) (fun j => P.ksum n j (roll N v j))]
    exact sub_nonneg.mpr P.d_le

lemma envelope_avg (hN : 2 * n + 2 ≤ N) (ht : t < n) (v : Field N) (hL : 1 < L)
    (s : Finset V) (hs : ∀ a ∈ s, 0 ≤ a.2 ∧ a.2 ≤ n) :
    avg (P.given n (roll N v)) (fun u =>
      cost L (envelope t (v ∘ atRow N n t) (shifted n t u) s)) ≤
      (2 + (1 - P.d) * L) * cost L s := by
  let p := P.given n (roll N v)
  let f (u : Field N) (a : V) := ind (extra t (v ∘ atRow N n t) (shifted n t u) a)
  calc
    _ ≤ avg p (fun u => 2 * cost L s + ∑ a ∈ s, f u a * (L * weight L a)) :=
      avg_mono (fun i => P.knonneg n i _) fun _ _ => cost_le hL s fun a ha => (hs a ha).1
    _ = 2 * cost L s + ∑ a ∈ s, avg p (fun u => f u a) * (L * weight L a) := by
      rw [avg_add, avg_const (p := p) (fun i => P.ksum n i (roll N v i))]
      simp only [avg, mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]
    _ ≤ _ := by
      rw [add_mul]
      apply add_le_add le_rfl
      rw [cost, mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [mul_assoc (1 - P.d)]
      exact mul_le_mul_of_nonneg_right (P.extra_le hN ht v a (hs _ ha))
        (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))

end Params

-- The horizontal endpoints are allowed to move in by one per step. At the last
-- step a subpath will be cropped at the actual sides of the box.
def spanLR (o : Bonds) (S : V → Prop) (l r : ℤ) :=
  ∃ a b : V, a.1 ≤ l ∧ r ≤ b.1 ∧ Path o S a b

def band (n : ℕ) (v : V) := 0 ≤ v.2 ∧ v.2 ≤ n

def charges (n k t : ℕ) (L M : ℝ) (o : Bonds) : Set ℝ :=
  {x | x = L^n ∨ ∃ s : Finset V, (∀ a ∈ s, band n a) ∧
    spanLR o (· ∈ s) ((t : ℤ) - n) (k + (n : ℤ) - t) ∧ x = M^(n-t) * cost L s}

def clip (n k t : ℕ) (L M : ℝ) (o : Bonds) := sInf (charges n k t L M o)

lemma charges_nn (hL : 1 < L) (hM : 1 ≤ M) : ∀ x ∈ charges n k t L M o, 0 ≤ x := by
  have l := (zero_lt_one.trans hL).le
  have m := zero_le_one.trans hM
  rintro x (rfl | ⟨s,_,_,rfl⟩)
  · exact pow_nonneg l _
  · exact mul_nonneg (pow_nonneg m _) (sum_nonneg fun _ _ => pow_nonneg l _)

lemma clip_le (hL : 1 < L) (hM : 1 ≤ M) : clip n k t L M o ≤ L^n :=
  csInf_le ⟨0,charges_nn hL hM⟩ (.inl rfl)

lemma clip_span (hL : 1 < L) (hM : 1 ≤ M) (s : Finset V) (hs : ∀ v ∈ s, 0 ≤ v.2)
    (h : spanLR o (· ∈ s) ((t : ℤ) - n) (k + (n : ℤ) - t)) :
    clip n k t L M o ≤ M^(n-t) * cost L s := by
  by_cases hb : ∀ v ∈ s, band n v
  · exact csInf_le ⟨0,charges_nn hL hM⟩ (.inr ⟨s,hb,h,rfl⟩)
  push Not at hb
  obtain ⟨v,hv,hb⟩ := hb
  have h' := hs v hv
  have l := (zero_lt_one.trans hL).le
  have hcost : L^n ≤ cost L s :=
    (pow_le_pow_right₀ hL.le (show n ≤ v.2.toNat by unfold band at hb; omega)).trans
      (single_le_sum (f := weight L) (fun _ _ => pow_nonneg l _) hv)
  exact (clip_le hL hM).trans (hcost.trans
    (le_mul_of_one_le_left ((pow_nonneg l n).trans hcost) (one_le_pow₀ hM)))

lemma Params.clip_step (P : Params) (hN : 2 * n + 2 ≤ N) (ht : t < n) (hL : 1 < L)
    (hM : 1 ≤ M) (hm : M = 2 + (1 - P.d) * L) (k : ℕ) :
    P.expAt N n (t+1) (clip n k (t+1) L M) ≤ P.expAt N n t (clip n k t L M) := by
  rw [expAt, ← P.new_law, expAt, ← P.old_law]
  apply avg_mono (P.snonneg n)
  intro v _
  rw [← avg_const (fun i => P.ksum n i (v i)) (avg _ _)]
  apply avg_mono (fun i => P.knonneg n i (v i))
  intro z hz
  classical
  unfold clip
  apply le_csInf ⟨L^n, Or.inl rfl⟩
  rintro x (rfl | ⟨s,hs,⟨a,b,ha,hb,p⟩,rfl⟩)
  · rw [← avg_const (fun i => P.ksum n i (Params.roll N v i)) (L^n)]
    exact avg_mono (fun i => P.knonneg n i _) fun _ _ => clip_le hL hM
  let E (u : Field N) := envelope t (v ∘ atRow N n t) (shifted n t u) s
  have d : n-t = n-(t+1)+1 := by omega
  rw [d, pow_succ, mul_assoc]
  have bound := P.envelope_avg hN ht v hL s hs
  rw [← hm] at bound
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (pow_nonneg (zero_le_one.trans hM) _))
  rw [← avg_mul]
  apply avg_mono (fun i => P.knonneg n i _)
  intro u hu
  have h := P.compatible hN ht v z u hz hu
  have sub (a : V) (j : a ∈ s) : a ∈ E u ∧ (a.1-1,a.2) ∈ E u ∧
      ((t : ℤ) < a.2 → detour (v ∘ atRow N n t) (shifted n t u) a → (a.1,a.2+1) ∈ E u) :=
    ⟨mem_union_left _ (mem_union_left _ j), mem_union_left _ (mem_union_right _
      (mem_image_of_mem _ j)), fun l f => mem_union_right _ (mem_image_of_mem _
      (mem_filter.mpr ⟨j,l,f⟩))⟩
  obtain ⟨a',b',f,g,q⟩ := h.fwd p (by intro e; subst b; omega) hs sub
  apply clip_span hL hM (E u)
  · intro x hx
    simp only [E, envelope, mem_union, mem_image, mem_filter] at hx
    rcases hx with (j | ⟨r,j,rfl⟩) | ⟨r,⟨j,_⟩,rfl⟩
    · exact (hs _ j).1
    · exact (hs _ j).1
    · have := (hs _ j).1; omega
  · have := fwd_bounds f
    have := fwd_bounds g
    exact ⟨a',b',by omega,by omega,q⟩

/-! ## Rectangular crossings -/

def rect (l r b h : ℤ) (v : V) := l ≤ v.1 ∧ v.1 ≤ r ∧ b ≤ v.2 ∧ v.2 ≤ h

def H (l r b h : ℤ) (o : Bonds) := spanLR o (rect l r b h) l r

def B (l r b h : ℤ) (o : Bonds) :=
  ∃ u v : V, u.2 = b ∧ v.2 = h ∧ Path o (rect l r b h) u v

variable {l r lo hi : ℤ}

lemma Path.trim (p : Path o S a b) (f : V → ℤ)
    (step : ∀ x y, Adj o x y → f y ≤ f x + 1) (ha : f a ≤ hi) (hb : hi ≤ f b) :
    ∃ u, f u = hi ∧ Path o (fun v => S v ∧ f v ≤ hi) a u := by
  suffices (f b < hi ∧ Path o (fun v => S v ∧ f v ≤ hi) a b) ∨
      ∃ u, f u = hi ∧ Path o (fun v => S v ∧ f v ≤ hi) a u from
    this.resolve_left fun g => (not_lt.mpr hb) g.1
  clear hb
  induction p with
  | nil h =>
    rcases ha.lt_or_eq with e | e
    · exact .inl ⟨e,.nil ⟨h,ha⟩⟩
    · exact .inr ⟨a,e,.nil ⟨h,ha⟩⟩
  | @snoc x y _ e hy ih =>
    rcases ih with ⟨hx,q⟩ | g
    · have h := step _ _ e
      have u := q.snoc e ⟨hy, by omega⟩
      by_cases j : f y < hi
      · exact .inl ⟨j,u⟩
      · exact .inr ⟨y,by omega,u⟩
    · exact .inr g

lemma cropH (lr : l ≤ r) (p : spanLR o (fun v => lo ≤ v.2 ∧ v.2 ≤ hi) l r) : H l r lo hi o := by
  obtain ⟨a,b,ha,hb,p⟩ := p
  obtain ⟨d,hd,q⟩ := p.trim Prod.fst (by rintro _ _ (e|e) <;> cases e <;> omega) (ha.trans lr) hb
  obtain ⟨z,hz,u⟩ := q.symm.trim (hi := -l) (fun v => -v.1)
    (by rintro _ _ (e|e) <;> cases e <;> omega) (by omega) (by omega)
  exact ⟨z,d,by omega,hd.ge,u.symm.mono fun v hv => ⟨by omega,hv.1.2,hv.1.1⟩⟩

lemma cropB (bh : lo ≤ hi) (p : Path o S a b) (ha : a.2 = lo) (hb : hi ≤ b.2)
    (hs : ∀ v, S v → l ≤ v.1 ∧ v.1 ≤ r ∧ lo ≤ v.2) : B l r lo hi o := by
  obtain ⟨d,hd,q⟩ := p.trim Prod.snd (by rintro _ _ (e|e) <;> cases e <;> omega)
    (ha.le.trans bh) hb
  refine ⟨a,d,ha,hd,q.mono fun v hv => ?_⟩
  exact ⟨(hs _ hv.1).1,(hs _ hv.1).2.1,(hs _ hv.1).2.2,hv.2⟩

lemma h_shrink {l' r' lo' hi' : ℤ} (p : H l r lo hi o)
    (g : l ≤ l') (j : l' ≤ r') (e : r' ≤ r) (f : lo' ≤ lo) (h : hi ≤ hi') : H l' r' lo' hi' o := by
  obtain ⟨x,y,u,v,q⟩ := p
  exact cropH j ⟨x,y,u.trans g,e.trans v,q.mono fun _ a => ⟨f.trans a.2.2.1,a.2.2.2.trans h⟩⟩

lemma b_shrink {l' r' hi' : ℤ} (p : B l r lo hi o)
    (g : l' ≤ l) (e : r ≤ r') (f : lo ≤ hi') (h : hi' ≤ hi) : B l' r' lo hi' o := by
  obtain ⟨x,y,u,v,q⟩ := p
  exact cropB f q u (h.trans v.ge) fun _ a => ⟨g.trans a.1,a.2.1.trans e,a.2.2.1⟩

lemma Path.map (p : Path o S a b) (F : V → V) (hs : ∀ v, S v → U (F v))
    (he : ∀ x y, S x → S y → Edge o x y → Edge c (F x) (F y)) : Path c U (F a) (F b) := by
  induction p with
  | nil h => exact .nil (hs _ h)
  | snoc q e hy ih => exact ih.snoc (Or.imp (he _ _ q.stop hy) (he _ _ hy q.stop) e) (hs _ hy)

lemma edge_mono (h : o ≤ c) (x y : V) (e : Edge o x y) : Edge c x y := by
  have f {i j : Bool} (k : i ≤ j) (l : i) : j := by subst i; exact top_unique k
  cases e with
  | east j => exact .east (f (h _).1 j)
  | north j => exact .north (f (h _).2.2 j)
  | diag j => exact .diag (f (h _).2.1 j)

lemma h_mono (x : o ≤ c) (y : H l r lo hi o) : H l r lo hi c := by
  obtain ⟨a,b,f,g,h⟩ := y
  exact ⟨a,b,f,g,h.weaken (edge_mono x)⟩

lemma b_mono (x : o ≤ c) (y : B l r lo hi o) : B l r lo hi c := by
  obtain ⟨a,b,f,g,h⟩ := y
  exact ⟨a,b,f,g,h.weaken (edge_mono x)⟩

-- The two labels are compared along the sides of an elementary cell of the two
-- index paths. The integral of D dL vanishes when the two steps are disjoint.
def leftOf (a b : V) : ℤ := if a.1 ≤ b.1 then 1 else 0
def belowOf (a b : V) : ℤ := if a.2 ≤ b.2 then 1 else 0
def flux (a b x y : V) := (leftOf b y - leftOf a x) * (belowOf b y + belowOf a x)

def short (a b : V) :=
  a.1 - 1 ≤ b.1 ∧ b.1 ≤ a.1 + 1 ∧ a.2 - 1 ≤ b.2 ∧ b.2 ≤ a.2 + 1 ∧
  a.1 - a.2 - 1 ≤ b.1 - b.2 ∧ b.1 - b.2 ≤ a.1 - a.2 + 1

lemma small {x y : V} (e : Adj o x y) : short x y := by
  unfold short
  rcases e with e | e <;> cases e <;> omega

set_option maxHeartbeats 2000000 in
-- The cell identity splits on eight integer coordinate comparisons.
lemma cell {x y : V} (p : short a b) (q : short x y)
    (e : a ≠ x) (f : a ≠ y) (g : b ≠ x) (h : b ≠ y) :
    flux a b y y - flux a b x x = flux b b x y - flux a a x y := by
  simp only [short, Ne, Prod.ext_iff] at p q e f g h
  unfold flux leftOf belowOf
  split_ifs <;> omega

-- Integrate along the horizontal walk, retaining the endpoint terms in the
-- difference formula. No enumeration of walks or choice of a simple path is needed.
lemma potential (p : Path o S a b) (disj : ∀ i j, S i → U j → i ≠ j) :
    ∃ F : V → ℤ, (∀ x y, U x → U y → Adj o x y →
      F y - F x = flux b b x y - flux a a x y) ∧
      (∀ x, (∀ i, S i → x.2 < i.2) → F x = 0) ∧
      (∀ x, (∀ i, S i → i.2 ≤ x.2) → F x = (leftOf b x - leftOf a x) * 2) := by
  induction p with
  | nil _ => exact ⟨fun _ => 0, by simp⟩
  | @snoc i j p e hj ih =>
    obtain ⟨F,m,r,s⟩ := ih
    refine ⟨fun x => F x + flux i j x x, ?_, ?_, ?_⟩
    · intro x y hx hy f
      linarith only [m x y hx hy f, cell (small e) (small f) (disj i x p.stop hx)
        (disj i y p.stop hy) (disj j x hj hx) (disj j y hj hy)]
    · intro x h
      simp [r x h, flux, belowOf, not_le.mpr (h _ p.stop), not_le.mpr (h _ hj)]
    · intro x h
      simp only [s x h, flux, belowOf, h _ hj, h _ p.stop, ↓reduceIte]
      ring

lemma separated {u v : V} (p : Path o S a b) (q : Path o U u v)
    (s : ∀ x, S x → u.2 < x.2 ∧ x.2 ≤ v.2)
    (r : ∀ y, U y → a.1 ≤ y.1 ∧ y.1 < b.1) : ∃ i, S i ∧ U i := by
  by_contra! h
  obtain ⟨F,m,f,g⟩ := potential p (fun i j hi hj e => h i hi (e ▸ hj))
  have same {y : V} (w : Path o U u y) : F y = F u := by
    induction w with
    | nil => rfl
    | snoc w e hy ih =>
      have d := m _ _ w.stop hy e
      simp only [flux, leftOf, (r _ w.stop).1, (r _ hy).1, not_le.mpr (r _ w.stop).2,
        not_le.mpr (r _ hy).2, ↓reduceIte, sub_self, zero_mul] at d
      omega
  have k := same q
  rw [f u (fun i hi => (s i hi).1), g v (fun i hi => (s i hi).2)] at k
  simp [leftOf, (r v q.stop).1, not_le.mpr (r v q.stop).2] at k

lemma Path.inside (p : Path o S a b) : Path o (fun v => S v ∧ Path o S a v) a b := by
  induction p with
  | nil h => exact .nil ⟨h,.nil h⟩
  | snoc q e hy ih => exact ih.snoc e ⟨hy,q.snoc e hy⟩

lemma meet {u v : V} (p : Path o S a b) (q : Path o U u v)
    (s : ∀ x, S x → u.2 < x.2 ∧ x.2 ≤ v.2)
    (r : ∀ y, U y → a.1 ≤ y.1 ∧ y.1 < b.1) :
    ∃ i, Path o S a i ∧ Path o U u i ∧ Path o U v i := by
  obtain ⟨i,⟨_,h⟩,⟨⟨_,g⟩,e⟩⟩ := separated p.inside q.inside.symm.inside.symm
    (fun _ h => s _ h.1) (fun _ h => r _ h.1.1)
  exact ⟨i,h,g,e.mono fun _ z => z.1⟩

-- Give the horizontal join one extra column on the right so its two endpoint
-- labels are constant even if the preceding vertical path touches the boundary.
lemma stack {w W y m : ℤ} (hw : w ≤ W) (hy : 0 ≤ y) (hm : 0 < m)
    (p : B 0 W 0 (y + 4 * m) o) (q : B 0 w (y + m) (y + 5 * m) o)
    (h : H 0 (W + 1) (y + 2 * m) (y + 3 * m) o) : B 0 (W + 1) 0 (y + 5 * m) o := by
  obtain ⟨a,b,hl,hr,h⟩ := h
  obtain ⟨u,v,hu,hv,p⟩ := p
  obtain ⟨x,z,hx,hz,q⟩ := q
  obtain ⟨i,f,g,_⟩ := meet h p (by unfold rect; intros; omega) (by unfold rect; intros; omega)
  obtain ⟨j,s,_,e⟩ := meet h q (by unfold rect; intros; omega) (by unfold rect; intros; omega)
  refine ⟨u,z,hu,hz, (g.mono ?_).trans (((f.symm.trans s).mono ?_).trans (e.symm.mono ?_))⟩
  all_goals unfold rect; intros; omega

/-! ## Homogeneous laws -/

structure Grid where
  p : ℝ
  q : ℝ
  r : ℝ
  hp : p ∈ Set.Ioo (0 : ℝ) 1
  hq : q ∈ Set.Ico (0 : ℝ) 1
  hr : r ∈ Set.Ioo (0 : ℝ) 1

def square (p : ℝ) (h : p ∈ Set.Ioo (0 : ℝ) 1) : Grid :=
  ⟨p,0,1-p,h,⟨le_rfl,one_pos⟩,sub_pos.mpr h.2,sub_lt_self _ h.1⟩

def Params.grid (P : Params) : Grid := ⟨P.p,P.q,P.r,P.hp,⟨P.hq.1.le,P.hq.2⟩,P.hr⟩

def embed (N : ℕ) (v : V) : Board N := (v.1,v.2)

def shift (x y : ℤ) (o : Bonds) (v : V) := o (v.1 + x, v.2 + y)

def flipT (z : T) : T := (z.2.2,z.2.1,z.1)

def turn (o : Bonds) (v : V) := flipT (o v.swap)

namespace Grid

variable (G : Grid) (N : ℕ)

def law := localWeight G.p G.q G.r

def pr (E : Bonds → Prop) := avg (fun _ : Board N => G.law)
  (fun z => ind (E (z ∘ embed N)))

lemma nn (z : T) : 0 ≤ G.law z := by
  have h : 0 ≤ edgeWeight G.q z.2.1 := by
    unfold edgeWeight; split
    · exact G.hq.1
    · exact (sub_pos.mpr G.hq.2).le
  have f {x : ℝ} (e : x ∈ Set.Ioo (0 : ℝ) 1) (b : Bool) : 0 ≤ edgeWeight x b := by
    cases b
    · exact (sub_pos.mpr e.2).le
    · exact e.1.le
  exact mul_nonneg (mul_nonneg (f G.hp _) h) (f G.hr _)

lemma mono {E F : Bonds → Prop} (h : ∀ o, E o → F o) : G.pr N E ≤ G.pr N F :=
  avg_mono (fun _ => G.nn) fun _ _ => ind_mono (h _)

lemma fkg_le {E F : Bonds → Prop} (he : ∀ {o c}, o ≤ c → E o → E c)
    (hf : ∀ {o c}, o ≤ c → F o → F c) :
    G.pr N E * G.pr N F ≤ G.pr N (fun o => E o ∧ F o) := by
  let p := fun _ : Board N => G.law
  let f (E : Bonds → Prop) (z : Field N) := ind (E (z ∘ embed N))
  have hm (x y : Field N) : wt p x * wt p y ≤ wt p (x ⊓ y) * wt p (x ⊔ y) := by
    have h (a : ℝ) (b c : Bool) : edgeWeight a b * edgeWeight a c =
        edgeWeight a (b ⊓ c) * edgeWeight a (b ⊔ c) := by
      rcases le_total b c with h | h
      · rw [inf_eq_left.mpr h,sup_eq_right.mpr h]
      · rw [inf_eq_right.mpr h,sup_eq_left.mpr h,mul_comm]
    apply le_of_eq
    simp only [wt, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [p, law, localWeight, Pi.inf_apply, Pi.sup_apply, Prod.fst_inf, Prod.snd_inf,
      Prod.fst_sup, Prod.snd_sup]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (edgeWeight G.p (x i).1),
      h G.p (x i).1 (y i).1, h G.q (x i).2.1 (y i).2.1, h G.r (x i).2.2 (y i).2.2]
    ring
  have z := fkg (f E) (f F) (wt p) (wt_nonneg fun _ => G.nn) (fun _ => ind_nonneg _)
    (fun _ => ind_nonneg _) (fun _ _ e => ind_mono (he (fun i => e (embed N i))))
    (fun _ _ e => ind_mono (hf (fun i => e (embed N i)))) hm
  rw [wt_sum (p := p) (fun _ => sum_localWeight _ _ _), one_mul] at z
  apply z.trans_eq
  refine sum_congr rfl fun x _ => ?_
  change wt p x * (ind (E (x ∘ embed N)) * ind (F (x ∘ embed N))) =
    wt p x * ind (E (x ∘ embed N) ∧ F (x ∘ embed N))
  by_cases h : E (x ∘ embed N)
  · rw [ind_yes h, one_mul, show (E (x ∘ embed N) ∧ F (x ∘ embed N)) = F (x ∘ embed N) from
      propext ⟨And.right, fun h' => ⟨h,h'⟩⟩]
  · rw [ind_no h, zero_mul, ind_no (show ¬(E (x ∘ embed N) ∧ F (x ∘ embed N)) from
      fun a => h a.1)]

lemma shift_pr (x y : ℤ) (E : Bonds → Prop) :
    G.pr N (fun o => E (shift x y o)) = G.pr N E := by
  let e := Equiv.addRight (embed N (x,y))
  have h := avg_regroup G.p (fun _ => G.q) (fun _ => G.r) e e e (fun _ => rfl)
    (fun _ => rfl) (fun z => ind (E (z ∘ embed N)))
  have eq (z : Field N) : regroup e e e z ∘ embed N = shift x y (z ∘ embed N) := by
    funext v
    simp [regroup, shift, e, embed]
  simp only [eq] at h
  exact h

def swap : Grid := ⟨G.r,G.q,G.p,G.hr,G.hq,G.hp⟩

lemma turn_pr (E : Bonds → Prop) : G.pr N (fun o => E (turn o)) = G.swap.pr N E := by
  let e : Equiv.Perm (Field N) := ⟨fun z i => flipT (z i.swap), fun z i => flipT (z i.swap),
    fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv e _ _ fun z => ?_
  congr 1
  · refine Fintype.prod_equiv (Equiv.prodComm _ _) _ _ fun i => ?_
    simp only [e, swap, law, localWeight, flipT, Equiv.prodComm_apply, Equiv.coe_fn_mk,
      Prod.swap_swap]
    ring

end Grid

lemma unshift_edge (x y : ℤ) {a b : V} (e : Edge (shift x y o) a b) :
    Edge o (a.1 + x, a.2 + y) (b.1 + x, b.2 + y) := by
  cases e with
  | @east u v h => simpa [add_right_comm] using
      (Edge.east (o := o) (x := u+x) (y := v+y) h)
  | @diag u v h => simpa [add_right_comm] using
      (Edge.diag (o := o) (x := u+x) (y := v+y) h)
  | @north u v h => simpa [add_right_comm] using
      (Edge.north (o := o) (x := u+x) (y := v+y) h)

lemma shiftH (G : Grid) (N : ℕ) (x y : ℤ) :
    G.pr N (H l r lo hi) ≤ G.pr N (H (l+x) (r+x) (lo+y) (hi+y)) := by
  rw [← G.shift_pr N x y (H l r lo hi)]
  apply G.mono
  rintro o ⟨a,b,ha,hb,q⟩
  refine ⟨_,_,?_,?_,q.map (fun v => (v.1+x,v.2+y)) ?_ (fun _ _ _ _ => unshift_edge _ _)⟩
  all_goals intros; simp only [rect] at *; omega

lemma shiftB (G : Grid) (N : ℕ) (x y : ℤ) :
    G.pr N (B l r lo hi) ≤ G.pr N (B (l+x) (r+x) (lo+y) (hi+y)) := by
  rw [← G.shift_pr N x y (B l r lo hi)]
  apply G.mono
  rintro o ⟨a,b,ha,hb,q⟩
  refine ⟨_,_,?_,?_,q.map (fun v => (v.1+x,v.2+y)) ?_ (fun _ _ _ _ => unshift_edge _ _)⟩
  all_goals intros; simp only [rect] at *; omega

lemma Path.turn (p : Path o (rect l r lo hi) a b) :
    Path (turn o) (rect lo hi l r) a.swap b.swap := by
  refine p.map _ (by simp only [rect,Prod.fst_swap,Prod.snd_swap]; tauto) ?_
  intro x y _ _ e
  cases e with
  | east h => exact .north h
  | north h => exact .east h
  | diag h => exact .diag h

lemma turnB (G : Grid) (N : ℕ) : G.pr N (B l r lo hi) ≤ G.swap.pr N (H lo hi l r) := by
  rw [← G.turn_pr]
  apply G.mono
  rintro o ⟨u,v,f,g,p⟩
  exact ⟨_,_,f.le,g.ge,p.turn⟩

lemma turnH (G : Grid) (N : ℕ) : G.pr N (H l r lo hi) ≤ G.swap.pr N (B lo hi l r) := by
  rw [← G.turn_pr]
  apply G.mono
  rintro o ⟨u,v,f,g,p⟩
  exact ⟨_,_,le_antisymm f p.start.1,le_antisymm p.stop.2.1 g,p.turn⟩

open Filter

def AllH (G : Grid) := ∀ k : ℕ, 0 < k → ∃ δ : ℝ, 0 < δ ∧
  ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, δ ≤ G.pr N (H 0 (↑(k * n)) 0 n)

def Seed (G : Grid) := ∃ D : ℕ, 0 < D ∧ ∃ δ : ℝ, 0 < δ ∧
  ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, δ ≤ G.pr N (B 0 (↑(D * n)) 0 (4 * n))

lemma stack_prob {G : Grid} {w W y m : ℤ} {a b d : ℝ}
    (hw : w ≤ W) (hy : 0 ≤ y) (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (p : a ≤ G.pr N (B 0 W 0 (y + 4 * m))) (q : b ≤ G.pr N (B 0 w 0 (4 * m)))
    (h : d ≤ G.pr N (H 0 (W + 1) 0 m)) : a * b * d ≤ G.pr N (B 0 (W + 1) 0 (y + 5 * m)) := by
  have q' : b ≤ G.pr N (B 0 w (y+m) (y+5*m)) := by
    convert q.trans (shiftB G N 0 (y+m)) using 2; ring_nf
  have h' : d ≤ G.pr N (H 0 (W+1) (y+2*m) (y+3*m)) := by
    convert h.trans (shiftH G N 0 (y+2*m)) using 2; ring_nf
  have a' := (mul_le_mul p q' hb (ha.trans p)).trans (G.fkg_le N b_mono b_mono)
  refine ((mul_le_mul a' h' hd ((mul_nonneg ha hb).trans a')).trans
    (G.fkg_le N (fun e t => ⟨b_mono e t.1,b_mono e t.2⟩) h_mono)).trans ?_
  exact G.mono N fun _ t => stack hw hy hm t.1.1 t.1.2 t.2

lemma stack_many {G : Grid} {D m j : ℕ} {δ ε : ℝ} (hm : 0 < m) (hj : j ≤ m)
    (hd : 0 < δ) (he : 0 < ε) (p : δ ≤ G.pr N (B 0 (↑(D * m)) 0 (4 * m)))
    (q : ε ≤ G.pr N (H 0 (↑((D + 1) * m)) 0 m)) :
    δ * (δ * ε)^j ≤ G.pr N (B 0 (↑(D * m) + j) 0 (j * (m : ℤ) + 4 * m)) := by
  induction j with
  | zero => simpa using p
  | succ j ih =>
    have lower := ih (by omega)
    have sub : ε ≤ G.pr N (H 0 (↑(D*m) + j + 1) 0 m) := by
      rw [Nat.add_mul,one_mul] at q
      exact q.trans (G.mono N fun _ z => h_shrink z le_rfl (by omega) (by omega) le_rfl le_rfl)
    have f := stack_prob (by omega) (by positivity) (by positivity) (by positivity) hd.le he.le
      lower p sub
    rw [pow_succ]
    convert f using 1 <;> push_cast <;> ring_nf

lemma glue {G : Grid} (p : AllH G) (s : Seed G) : AllH G.swap := by
  obtain ⟨D,_,δ,hd,v⟩ := s
  obtain ⟨ε,he,h⟩ := p (D+1) (by omega)
  intro k hk
  let j := k * (2 * (D+1))
  refine ⟨δ * (δ*ε)^j, by positivity, ?_⟩
  have big := StatMech.KingmanAE.tendsto_natDiv_atTop (show 0 < D+1 by omega)
  filter_upwards [big.eventually h, big.eventually v, big.eventually (eventually_ge_atTop j),
    big.eventually (eventually_gt_atTop 0)] with n hor ver hj hm
  filter_upwards [hor, ver] with N hN vN
  let m := n / (D+1)
  have lower := Nat.div_mul_le_self n (D+1)
  have upper : n < (m + 1) * (D+1) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  have l : D*m+j ≤ n := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ D] at lower
    dsimp [m] at *; omega
  have u : k*n ≤ j*m := by
    have e : n ≤ 2 * (D+1) * m := by
      rw [add_mul,one_mul] at upper
      have f := Nat.mul_le_mul_right (D+1) (show 1 ≤ m from hm)
      rw [Nat.one_mul] at f
      rw [Nat.mul_assoc, Nat.mul_comm (D+1)]
      omega
    exact (Nat.mul_le_mul_left k e).trans_eq (Nat.mul_assoc k _ _).symm
  refine ((stack_many hm hj hd he vN hN).trans ?_).trans (turnB G N)
  apply G.mono
  intro o ho
  refine b_shrink ho le_rfl ?_ (by positivity) ?_
  · exact_mod_cast l
  · have e : (↑(k*n) : ℤ) ≤ j * (m : ℤ) := by exact_mod_cast u
    exact e.trans (le_add_of_nonneg_right (by positivity))

/-! ## Entry and exit laws for the moving boundary -/

def Agree (n : ℕ) (o c : Bonds) := ∀ x y : ℤ, 0 ≤ y → y ≤ n →
  (o (x,y)).1 = (c (x,y)).1 ∧ (y < n → (o (x,y)).2 = (c (x,y)).2)

lemma Agree.symm (h : Agree n o c) : Agree n c o := fun x y l u =>
  ⟨(h x y l u).1.symm, fun g => ((h x y l u).2 g).symm⟩

lemma Agree.path (h : Agree n o c) (p : Path o S a b) (hs : ∀ v, S v → band n v) :
    Path c S a b := by
  refine p.map id (fun _ g => g) ?_
  intro x y hx hy e
  obtain ⟨h₀,h₁⟩ := hs _ hx
  have h₂ := (hs _ hy).2
  cases e with
  | @east i j g => exact .east ((h i j h₀ h₁).1.symm.trans g)
  | @north i j g => exact .north ((congrArg Prod.snd ((h i j h₀ h₁).2 (by omega))).symm.trans g)
  | @diag i j g => exact .diag ((congrArg Prod.fst ((h i j h₀ h₁).2 (by omega))).symm.trans g)

def InBand (n : ℕ) (E : Bonds → Prop) := ∀ {o c}, Agree n o c → E o → E c

lemma h_band (f : 0 ≤ lo) (g : hi ≤ n) : InBand n (H l r lo hi) := by
  rintro o c h ⟨a,b,u,v,p⟩
  exact ⟨a,b,u,v,h.path p fun _ j => ⟨f.trans j.2.2.1,j.2.2.2.trans g⟩⟩

lemma b_band (f : 0 ≤ lo) (g : hi ≤ n) : InBand n (B l r lo hi) := by
  rintro o c h ⟨a,b,u,v,p⟩
  exact ⟨a,b,u,v,h.path p fun _ j => ⟨f.trans j.2.2.1,j.2.2.2.trans g⟩⟩

namespace Params

variable (P : Params)

-- On the unused rows redraw the non-horizontal bonds. The horizontal bonds have
-- parameter p everywhere, including on the two sides of the observation window.
def redraw (G : Grid) (n : ℕ) (i : Board N) (x y : T) : ℝ :=
  if P.diag n i = G.q ∧ P.vert n i = G.r then (if x = y then 1 else 0)
  else if x.1 = y.1 then edgeWeight G.q y.2.1 * edgeWeight G.r y.2.2 else 0

lemma redraw_sum (G : Grid) (i : Board N) (x : T) : ∑ y, P.redraw G n i x y = 1 := by
  by_cases e : P.diag n i = G.q ∧ P.vert n i = G.r
  · simp [redraw, e]
  · rcases x with ⟨_ | _,a,b⟩ <;>
      simp only [redraw, e, ↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool,
        Bool.true_eq_false, Bool.false_eq_true, edgeWeight_true, edgeWeight_false] <;> ring

lemma redraw_law (G : Grid) (g : P.p = G.p) (i : Board N) (y : T) :
    ∑ x, P.bonds n i x * P.redraw G n i x y = G.law y := by
  by_cases e : P.diag n i = G.q ∧ P.vert n i = G.r
  · simp [redraw, e, bonds, g, Grid.law]
  · rcases y with ⟨_ | _,a,b⟩ <;>
      simp only [redraw, e, ↓reduceIte, bonds, Grid.law, localWeight, g, Fintype.sum_prod_type,
        Fintype.sum_bool, Bool.true_eq_false, Bool.false_eq_true, edgeWeight_true,
        edgeWeight_false] <;> ring

lemma end_law {G : Grid} (g : P.p = G.p) (E : Bonds → Prop) (h : InBand n E)
    (e : ∀ (x y : ℤ), 0 ≤ y → y < n → let i := atRow N n t (x, y + 1)
      P.diag n i = G.q ∧ P.vert n i = G.r) :
    P.expAt N n t (fun o => ind (E o)) = G.pr N E := by
  let f (z : Field N) := ind (E (see n t z))
  let a := Equiv.addRight (embed N (0,(n : ℤ)-t))
  let b := Equiv.addRight (embed N (0,(n : ℤ)-t+1))
  have eq (z : Field N) : regroup a b b z ∘ embed N = see n t z := by
    funext v
    simp [see, a, b, regroup, embed, atRow, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have same := avg_regroup G.p (fun _ => G.q) (fun _ => G.r) a b b (fun _ => rfl)
    (fun _ => rfl) (fun z => ind (E (z ∘ embed N)))
  simp only [eq] at same
  apply Eq.trans _ same
  change avg (P.bonds n) f = avg (fun _ : Board N => G.law) f
  rw [← avg_bind (P.bonds n) (P.redraw G n) _ (P.redraw_law G g) f]
  refine sum_congr rfl fun z _ => congrArg (_ * ·) ?_
  let k := fun i => P.redraw G n i (z i)
  symm
  change avg k f = f z
  refine Eq.trans ?_ (avg_const (p := k) (fun i => P.redraw_sum G i _) (f z))
  refine sum_congr rfl fun u _ => ?_
  by_cases hw : wt k u = 0
  · simp [hw]
  have m (i : Board N) : P.redraw G n i (z i) (u i) ≠ 0 :=
    (prod_ne_zero_iff.mp hw) i (mem_univ _)
  have ok : Agree n (see n t z) (see n t u) := by
    intro x y hy hn
    constructor
    · have j := m (atRow N n t (x,y))
      unfold redraw at j
      change (z (atRow N n t (x,y))).1 = (u (atRow N n t (x,y))).1
      split at j <;> split at j <;> simp_all only [ne_eq, not_true_eq_false]
    · intro ht
      have j := m (atRow N n t (x,y+1))
      simp [redraw, e x y hy ht] at j
      simpa only [see] using congrArg Prod.snd j
  rw [show f u = f z from congrArg ind (propext ⟨h ok.symm,h ok⟩)]

lemma entry (hN : 2 * n + 2 ≤ N) (E : Bonds → Prop) (h : InBand n E) :
    P.expAt N n 0 (fun o => ind (E o)) = P.grid.pr N E := by
  apply P.end_law rfl E h
  intro x y hy hn
  have e : n < (atRow N n 0 (x,y+1)).2.val := by
    rw [atRow_val hN (Nat.zero_le n) x (y+1) (by omega) (by omega)]; omega
  simp [diag, vert, e, grid]

lemma exit (hN : 2 * n + 2 ≤ N) (E : Bonds → Prop) (h : InBand n E) :
    P.expAt N n n (fun o => ind (E o)) = (square P.p P.hp).pr N E := by
  apply P.end_law rfl E h
  intro x y hy hn
  have e : ¬ n < (atRow N n n (x,y+1)).2.val := by
    rw [atRow_val hN le_rfl x (y+1) (by omega) (by omega)]; omega
  simp [diag, vert, e, square]

lemma bnn (n : ℕ) (i : Board N) (z : T) : 0 ≤ P.bonds n i z := by
  rw [← local_marginal]
  exact sum_nonneg fun _ _ => mul_nonneg (P.snonneg _ _ _) (P.knonneg _ _ _ _)

lemma forward_pr {E F : Bonds → Prop} (hN : 2 * n + 2 ≤ N) (ht : t < n)
    (tr : ∀ {o c w}, Coupled t n o c w → E o → F c) :
    P.expAt N n t (fun o => ind (E o)) ≤ P.expAt N n (t+1) (fun o => ind (F o)) := by
  rw [expAt, ← P.old_law, expAt, ← P.new_law]
  apply avg_mono (P.snonneg n)
  intro v _
  rw [← avg_const (fun i => P.ksum n i (v i)) (avg (P.given n (roll N v)) _)]
  apply avg_mono (fun i => P.knonneg n i (v i))
  intro z hz
  rw [← avg_const (fun i => P.ksum n i (roll N v i)) (ind (E _))]
  exact avg_mono (fun i => P.knonneg n i _) fun u hu =>
    ind_mono (tr (P.compatible hN ht v z u hz hu))

lemma reverse_pr {E F : Bonds → Prop} (hN : 2 * n + 2 ≤ N) (ht : t < n)
    (tr : ∀ {o c w}, Coupled t n o c w → E c → F o) :
    P.expAt N n (t+1) (fun o => ind (E o)) ≤ P.expAt N n t (fun o => ind (F o)) := by
  rw [expAt, ← P.new_law, expAt, ← P.old_law]
  apply avg_mono (P.snonneg n)
  intro v _
  rw [← avg_const (fun i => P.ksum n i (v i)) (avg (P.given n (roll N v)) _)]
  apply avg_mono (fun i => P.knonneg n i (v i))
  intro z hz
  rw [← avg_const (fun i => P.ksum n i (roll N v i)) (ind (F _))]
  exact avg_mono (fun i => P.knonneg n i _) fun u hu =>
    ind_mono (tr (P.compatible hN ht v z u hz hu))

lemma to_tri (sq : AllH (square P.p P.hp)) : AllH P.grid := by
  intro k hk
  obtain ⟨δ,hd,h⟩ := sq (k+1) (by omega)
  refine ⟨δ,hd,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n nh hn
  filter_upwards [nh,eventually_ge_atTop (2*n+2)] with N hN big
  let r : ℤ := (↑((k+1)*n))
  have hr : (n : ℤ) < r := by
    have := Nat.mul_pos hk hn
    unfold r; rw [add_mul,one_mul]; omega
  let f (t : ℕ) := P.expAt N n t (fun o => ind (H ((n : ℤ)-t) r 0 n o))
  have desc (t : ℕ) (ht : t ≤ n) : f t ≤ f 0 := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      refine le_trans (P.reverse_pr big ht ?_) (ih (by omega))
      rintro o c w h ⟨a,b,u,v,p⟩
      obtain ⟨x,y,j,l,q⟩ := h.back (U := band n) p (by intro e; subst b; omega)
        (fun _ g => g.2.2) (by unfold band rect; intros; omega)
      have := back_bounds j
      have := back_bounds l
      exact cropH (by omega) ⟨x,y,by omega,by omega,q⟩
  have step := desc n le_rfl
  unfold f at step
  rw [sub_self, Nat.cast_zero, sub_zero, exit _ big _ (h_band le_rfl le_rfl),
    entry _ big _ (h_band le_rfl le_rfl)] at step
  refine (hN.trans step).trans ?_
  convert shiftH P.grid N (-(n : ℤ)) 0 (l := n) (r := r) (lo := 0) (hi := n) using 2
  simp [r,add_mul]

lemma mult_big {D : ℕ} (h : 0 < D) : Tendsto (fun n : ℕ => D * n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n h) tendsto_id

lemma seed_square (triV : AllH P.grid.swap) : Seed (square P.p P.hp) := by
  obtain ⟨δ,hd,h⟩ := triV 1 one_pos
  refine ⟨8, by omega, δ,hd,?_⟩
  have big := mult_big (show 0 < (4 : ℕ) by omega)
  filter_upwards [big.eventually h, big.eventually (eventually_gt_atTop 0)] with m nh hn
  let n := 4*m
  filter_upwards [nh,eventually_ge_atTop (2*n+2)] with N hN size
  rw [one_mul] at hN
  have seed : δ ≤ P.grid.pr N (B 0 n 0 n) := hN.trans (turnH P.grid.swap N)
  let f (t : ℕ) := P.expAt N n t (fun o => ind (B (-(t : ℤ)) n 0 n o))
  have grow (t : ℕ) (ht : t ≤ n) : f 0 ≤ f t := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      refine (ih (by omega)).trans (P.forward_pr size ht ?_)
      rintro o c w h ⟨a,b,u,v,p⟩
      obtain ⟨x,y,j,l,q⟩ := h.fwd (U := fun z => -((t+1 : ℕ) : ℤ) ≤ z.1 ∧ z.1 ≤ n ∧ 0 ≤ z.2)
        p (by intro e; subst b; omega) (fun _ g => g.2.2) (by unfold rect; intros; omega)
      exact cropB (by positivity) q ((fwd_bounds j).2.2.2 u)
        (v.ge.trans (fwd_bounds l).2.2.1) (fun _ g => g)
  have step := grow n le_rfl
  unfold f at step
  rw [Nat.cast_zero, neg_zero, entry _ size _ (b_band le_rfl le_rfl),
    exit _ size _ (b_band le_rfl le_rfl)] at step
  refine (seed.trans step).trans ?_
  convert shiftB (square P.p P.hp) N n 0 (l := -(n : ℤ)) (r := n) (lo := 0) (hi := n) using 2
  simp only [n, Nat.cast_mul, Nat.cast_ofNat, neg_add_cancel, add_zero]
  ring_nf

lemma exp_mono {f g : Bonds → ℝ} (h : ∀ o, f o ≤ g o) :
    P.expAt N n t f ≤ P.expAt N n t g := avg_mono (P.bnn n) fun _ _ => h _

lemma exp_const (N n t : ℕ) (c : ℝ) : P.expAt N n t (fun _ => c) = c :=
  avg_const (p := P.bonds n) (fun _ => sum_localWeight _ _ _) c

lemma exp_add (N n t : ℕ) (f g : Bonds → ℝ) :
    P.expAt N n t (fun o => f o + g o) = P.expAt N n t f + P.expAt N n t g := avg_add _ _ _

lemma exp_mul (N n t : ℕ) (a : ℝ) (f : Bonds → ℝ) :
    P.expAt N n t (fun o => a * f o) = a * P.expAt N n t f := avg_mul _ _ _

lemma inv_total (hN : 2 * n + 2 ≤ N) :
    n * P.gain * (square P.p P.hp).pr N (B 0 n 0 n) ≤
      P.expAt N n 0 (fun o => (height n n o : ℝ)) := by
  have desc (t : ℕ) (ht : t ≤ n) :
      P.expAt N n t (P.pay n (n-t) t) ≤ P.expAt N n 0 (P.pay n n 0) := by
    induction t with
    | zero => simp
    | succ t ih =>
      apply (P.inv_step hN ht _).trans
      rw [show n-(t+1)+1 = n-t by omega]
      exact ih (by omega)
  have d := desc n le_rfl
  rw [Nat.sub_self] at d
  rw [← P.exit hN _ (b_band le_rfl le_rfl), ← exp_mul]
  refine le_trans ?_ (d.trans ?_)
  · apply P.exp_mono
    intro o
    by_cases h : B 0 n 0 n o
    · obtain ⟨a,b,l,r,p⟩ := h
      have e : n ≤ height n 0 o := le_height (b := b)
        ⟨r,a,l,p.mono (by simp [window,rect])⟩
      have e' := e.antisymm (height_le _ _ _)
      rw [ind_yes (show B 0 n 0 n o from ⟨a,b,l,r,p⟩), pay, ite_eq_left e, ← e']
      linarith
    · rw [ind_no h, mul_zero]; exact P.pay_nonneg
  · exact P.exp_mono fun o => by simp [pay]

lemma seed_tri (sqV : AllH (square P.p P.hp).swap) : Seed P.grid := by
  obtain ⟨δ,hd,h⟩ := sqV 1 one_pos
  let c := P.gain * δ / 2
  have hc : 0 < c := half_pos (mul_pos P.gain_pos hd)
  obtain ⟨D,hD⟩ := exists_nat_gt (max (4 / c) 4)
  obtain ⟨l,r⟩ := max_lt_iff.mp hD
  have dr : 4 < (D : ℝ) * c := (div_lt_iff₀ hc).mp l
  have d : 4 < D := by exact_mod_cast r
  have big := mult_big (show 0 < D by omega)
  refine ⟨3*D, by omega, c,hc,?_⟩
  filter_upwards [big.eventually h, eventually_gt_atTop 0] with m nh hm
  let n := D*m
  have hn : 0 < n := Nat.mul_pos (by omega) hm
  have e : 4 * (m : ℤ) ≤ n := by exact_mod_cast Nat.mul_le_mul_right m d.le
  filter_upwards [nh, eventually_ge_atTop (2*n+2)] with N hN size
  rw [one_mul] at hN
  have seed : δ ≤ (square P.p P.hp).pr N (B 0 n 0 n) :=
    hN.trans (turnH (square P.p P.hp).swap N)
  have low := (mul_le_mul_of_nonneg_left seed
    (mul_nonneg (Nat.cast_nonneg n) P.gain_pos.le)).trans (P.inv_total size)
  let E := B (-(n : ℤ)) (n+(n : ℤ)) 0 (4*m)
  have high : P.expAt N n 0 (fun o => (height n n o : ℝ)) ≤
      P.expAt N n 0 (fun o => 4 * (m : ℝ) + n * ind (E o)) := by
    apply P.exp_mono
    intro o
    by_cases h : 4*m ≤ height n n o
    · obtain ⟨j,a,u,p⟩ := chosen_real n n o
      have f : E o := cropB (by positivity) p u (by omega) fun _ g => ⟨g.1,g.2.1,g.2.2.1⟩
      rw [ind_yes f,mul_one]
      exact (Nat.cast_le.mpr (height_le n n o)).trans (le_add_of_nonneg_left (by positivity))
    · have f : (height n n o : ℝ) ≤ 4 * m := by exact_mod_cast le_of_not_ge h
      exact f.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (ind_nonneg _)))
  rw [exp_add, exp_const, exp_mul, entry _ size E (b_band le_rfl e)] at high
  have cmp : c ≤ P.grid.pr N E := by
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by exact_mod_cast hn)
    have h₁ : 4 * (m : ℝ) ≤ n * c := by
      simp only [n, Nat.cast_mul]
      nlinarith [mul_le_mul_of_nonneg_right dr.le (Nat.cast_nonneg (α := ℝ) m)]
    have h₂ : n * P.gain * δ = 2 * (n * c) := by unfold c; ring
    linarith
  refine cmp.trans ?_
  convert shiftB P.grid N n 0 (l := -(n : ℤ)) (r := n+(n : ℤ)) (lo := 0) (hi := 4*m) using 2
  simp only [n, Nat.cast_mul, Nat.cast_ofNat, neg_add_cancel, add_zero]
  ring_nf

/-! ## Iteration in the forward direction -/

def error (L M : ℝ) (k n m : ℕ) := M^n * (((k : ℝ) + 2) * n + 1) * (m + 1) * L^m

lemma initial {m : ℕ} (hL : 1 < L) (hM : 1 ≤ M) (k : ℕ) (o : Bonds) :
    clip n (k*n) 0 L M o + L^n * ind (H (-(n : ℤ)) (↑(k*n) + n) 0 m o) ≤
      error L M k n m + L^n := by
  have l := zero_lt_one.trans hL
  have r := zero_lt_one.trans_le hM
  by_cases h : H (-(n : ℤ)) (↑(k*n) + n) 0 m o
  · rw [ind_yes h, mul_one]
    apply add_le_add_left
    let s := Icc (-(n : ℤ)) (↑(k*n) + n) ×ˢ Icc (0 : ℤ) m
    have hs (v : V) : v ∈ s ↔ rect (-(n : ℤ)) (↑(k*n) + n) 0 m v := by
      simp [s, rect, and_assoc]
    have p : spanLR o (· ∈ s) ((0 : ℕ) - (n : ℤ)) (↑(k*n) + n - (0 : ℕ)) := by
      obtain ⟨a,b,f,g,q⟩ := h
      exact ⟨a,b,by simpa using f, by simpa using g, q.mono fun v j => (hs v).mpr j⟩
    apply (clip_span hL hM s (fun v j => ((hs v).mp j).2.2.1) p).trans
    have bound : cost L s ≤ #s • L^m := sum_le_card_nsmul s _ _ fun v j => by
      have hh := ((hs v).mp j).2.2.2
      exact pow_le_pow_right₀ hL.le (by omega)
    have card : #s = ((k+2)*n+1)*(m+1) := by
      simp only [s, card_product, Int.card_Icc]
      rw [Nat.add_mul k 2 n]
      exact congrArg₂ (fun a b : ℕ => a*b) (by omega) (by omega)
    rw [card, nsmul_eq_mul] at bound
    refine (mul_le_mul_of_nonneg_left bound (pow_nonneg r.le (n-0))).trans_eq ?_
    rw [Nat.sub_zero]; unfold error; push_cast; ring
  · rw [ind_no h,mul_zero,add_zero]
    exact (clip_le hL hM).trans (le_add_of_nonneg_left (by unfold error; positivity))

lemma terminal (hL : 1 < L) (hM : 1 ≤ M) (k n : ℕ) (o : Bonds) :
    L^n ≤ clip n (k*n) n L M o + L^n * ind (H 0 (↑(k*n)) 0 n o) := by
  by_cases h : H 0 (↑(k*n)) 0 n o
  · rw [ind_yes h,mul_one]
    exact le_add_of_nonneg_left (le_csInf ⟨_,Or.inl rfl⟩ (charges_nn hL hM))
  rw [ind_no h,mul_zero,add_zero,clip]
  apply le_csInf ⟨_,Or.inl rfl⟩
  rintro x (rfl | ⟨s,hs,⟨a,b,f,g,p⟩,_⟩)
  · exact le_rfl
  · exact (h (cropH (by positivity) ⟨a,b,by simpa using f,by simpa using g,p.mono hs⟩)).elim

lemma compare {m : ℕ} (k : ℕ) (hN : 2 * n + 2 ≤ N) (hm : m ≤ n) (hL : 1 < L)
    (hM : 1 ≤ M) (eq : M = 2 + (1 - P.d) * L) :
    L^n * P.grid.pr N (H (-(n : ℤ)) (↑(k*n) + n) 0 m) ≤
      error L M k n m + L^n * (square P.p P.hp).pr N (H 0 (↑(k*n)) 0 n) := by
  have step (t : ℕ) (ht : t ≤ n) : P.expAt N n t (clip n (k*n) t L M) ≤
      P.expAt N n 0 (clip n (k*n) 0 L M) := by
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact (P.clip_step hN ht hL hM eq _).trans (ih (by omega))
  have a := P.exp_mono (t := 0) (n := n) (N := N) (initial (m := m) (n := n) hL hM k)
  have b := P.exp_mono (t := n) (n := n) (N := N) (terminal hL hM k n)
  rw [exp_add,exp_const,exp_mul,entry _ hN _ (h_band le_rfl (by exact_mod_cast hm))] at a
  rw [exp_add,exp_const,exp_mul,exit _ hN _ (h_band le_rfl le_rfl)] at b
  linarith only [a,b,step n le_rfl]

lemma error_small {D : ℕ} {δ : ℝ} (k : ℕ) (hL : 1 < L) (hM : 1 ≤ M) (lt : M < L)
    (hD : 0 < D) (e : L * (M / L) ^ D < 1) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, error L M k n (n/D) ≤ δ * L^n := by
  have l := zero_lt_one.trans hL
  have r := zero_lt_one.trans_le hM
  have z := div_pos r l
  have u := (div_lt_one l).mpr lt
  let C := (((k : ℝ) + 2) * (2*D) + 1) * 2
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (mul_nonneg l.le (pow_nonneg z.le _)) e).const_mul C
  rw [mul_zero] at lim
  have big := StatMech.KingmanAE.tendsto_natDiv_atTop hD
  filter_upwards [big.eventually (lim.eventually (gt_mem_nhds hd)),
    big.eventually (eventually_gt_atTop 0)] with n hb hm
  let m := n / D
  have ge : D * m ≤ n := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have upper : n < (m+1) * D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  have cmp : (n : ℝ) ≤ 2*D*m := by
    have a : n ≤ 2*D*m := by nlinarith [Nat.mul_le_mul_right D (show 1 ≤ m from hm)]
    exact_mod_cast a
  have one : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have a : (((k : ℝ)+2)*n+1)*(m+1) ≤ C * m^2 := by
    unfold C
    have b := mul_le_mul_of_nonneg_left cmp (show (0 : ℝ) ≤ k+2 by positivity)
    have b' : ((k : ℝ)+2)*n+1 ≤ ((k+2)*(2*(D : ℝ))+1)*m := by linarith
    exact (mul_le_mul b' (show (m : ℝ)+1 ≤ 2*m by linarith) (by positivity)
      (by positivity)).trans_eq (by ring)
  apply (div_le_iff₀ (pow_pos l n)).mp
  calc
    error L M k n m / L^n = (((k : ℝ)+2)*n+1)*(m+1) * (L^m * (M/L)^n) := by
      rw [div_pow]; unfold error; ring
    _ ≤ C * m^2 * (L^m * (M/L)^(D*m)) := by
      exact mul_le_mul a (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one z.le u.le ge)
        (pow_pos l m).le) (by positivity) (by unfold C; positivity)
    _ = C * (m^2 * (L * (M/L)^D)^m) := by rw [mul_pow,← pow_mul]; ring
    _ ≤ δ := le_of_lt hb

lemma to_square (triH : AllH P.grid) : AllH (square P.p P.hp) := by
  intro k hk
  let L := 4 / P.d
  let M := 2 + (1 - P.d) * L
  have l : 1 < L := (one_lt_div P.d_pos).mpr (by linarith [P.d_le])
  have m : 1 ≤ M := by unfold M; nlinarith [P.d_le]
  have lt : M < L := by
    have e : P.d * L = 4 := mul_div_cancel₀ _ P.d_pos.ne'
    unfold M; linarith
  have l0 := zero_lt_one.trans l
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_pos (zero_lt_one.trans_le m) l0).le ((div_lt_one l0).mpr lt)
  have f := z.const_mul L
  rw [mul_zero] at f
  obtain ⟨D,hD,e⟩ := ((eventually_gt_atTop 0).and (f.eventually (gt_mem_nhds one_pos))).exists
  let j := (k+2)*(2*D)
  obtain ⟨δ,hd,h⟩ := triH j (by unfold j; positivity)
  refine ⟨δ/2,half_pos hd,?_⟩
  have big := StatMech.KingmanAE.tendsto_natDiv_atTop hD
  filter_upwards [big.eventually h, big.eventually (eventually_gt_atTop 0),
    error_small k l m lt hD e (half_pos hd)] with n h₁ pos err
  let a := n/D
  have h₂ : n < (a+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  have h₃ : n ≤ 2*D*a := by nlinarith [Nat.mul_le_mul_right D (show 1 ≤ a from pos)]
  have h₄ : (k+2)*n ≤ j*a := by
    rw [show j = _ from rfl, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h₃
  filter_upwards [h₁, eventually_ge_atTop (2*n+2)] with N hN size
  have test : δ ≤ P.grid.pr N (H (-(n : ℤ)) (↑(k*n)+n) 0 a) := by
    refine (hN.trans (shiftH _ _ (-(n : ℤ)) 0)).trans (P.grid.mono N fun _ p => ?_)
    rw [Nat.add_mul] at h₄
    change k*n + 2*n ≤ j*(n/D) at h₄
    exact h_shrink p (by omega) (by omega) (by omega) (by omega) (by omega)
  have cmp := (mul_le_mul_of_nonneg_left test (pow_pos l0 n).le).trans
    (P.compare k size (Nat.div_le_self _ _) l m rfl)
  apply le_of_mul_le_mul_left _ (pow_pos l0 n)
  linarith only [cmp,err]

end Params

/-! ## Square laws and the critical square seed -/

open MeasureTheory StatMech.Lattice
open StatMech hiding edgeWeight
open MathlibExt.Probability.Percolation.RSWCriticalBondWanted
open scoped NNReal

abbrev Edges (N : ℕ) := Board N ⊕ Board N

def pairLaw (p r : ℝ) : Edges N → Bool → ℝ :=
  Sum.elim (fun _ => edgeWeight p) (fun _ => edgeWeight r)

def expand (x : Edges N → Bool) (v : V) : T :=
  (x (.inl (embed N v)), false, x (.inr (embed N v)))

def unzip (N : ℕ) : Field N ≃ (Edges N → Bool) × (Board N → Bool) where
  toFun z := (Sum.elim (fun i => (z i).1) (fun i => (z i).2.2), fun i => (z i).2.1)
  invFun y i := (y.1 (.inl i), y.2 i, y.1 (.inr i))
  left_inv _ := rfl
  right_inv y := by ext i <;> cases i <;> rfl

lemma square_avg {p : ℝ} (h : p ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (E : Bonds → Prop) :
    (square p h).pr N E = avg (pairLaw p (1-p)) (fun x : Edges N → Bool => ind (E (expand x))) := by
  unfold Grid.pr avg
  rw [← Equiv.sum_comp (unzip N).symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (fun _ => false) (mem_univ _)]
  · change (∏ i : Board N, localWeight p 0 (1-p) (x (.inl i), false, x (.inr i))) *
      ind (E (expand x)) = _
    simp [wt, Fintype.prod_sum_type, pairLaw, localWeight, prod_mul_distrib]
  · intro d _ hd
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
    have e : d i = true := by simpa using hi
    apply mul_eq_zero_of_left
    refine prod_eq_zero (mem_univ i) ?_
    change localWeight p 0 (1-p) (x (.inl i),d i,x (.inr i)) = 0
    simp [localWeight,e]

-- The projection lemma applies both to the infinite critical product and to
-- selecting the edges of a finite rectangle in a larger periodic array.
lemma bern_avg {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ≥0) (hp : ∀ i, p i ≤ 1)
    (E : (I → Bool) → Prop) :
    (Measure.infinitePi (fun i => bernoulliMeasure (p i) (hp i))).real {x | E x} =
      avg (fun i => edgeWeight (p i)) (fun x => ind (E x)) := by
  refine (inhom_real_eq_wprob p hp {x | E x}).trans ?_
  refine sum_congr rfl fun x _ => ?_
  have w (i : I) : (bernoulliMeasure (p i) (hp i)).real {x i} = edgeWeight (p i) (x i) := by
    rw [measureReal_def]
    cases x i <;> simp only [bernoulliMeasure_apply_false, bernoulliMeasure_apply_true,
      ENNReal.coe_toReal, NNReal.coe_sub (hp i), NNReal.coe_one, edgeWeight_true, edgeWeight_false]
  by_cases hx : E x <;> simp [Set.indicator, ind, hx, pweight, wt, w]

lemma restrict_avg {I J : Type} [Fintype J] [DecidableEq J]
    (p : I → ℝ≥0) (hp : ∀ i, p i ≤ 1) (f : J → I) (hf : Function.Injective f)
    (E : (J → Bool) → Prop) :
    (Measure.infinitePi (fun i => bernoulliMeasure (p i) (hp i))).real {x | E (x ∘ f)} =
      avg (fun i => edgeWeight (p (f i))) (fun x => ind (E x)) := by
  rw [← bern_avg (fun i => p (f i)) (fun i => hp (f i)) E]
  have h := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun i => bernoulliMeasure (p i) (hp i)) hf
  unfold Function.comp
  rw [← h, measureReal_def, measureReal_def, Measure.map_apply (by fun_prop)
    (Set.toFinite {x | E x}).measurableSet]
  rfl

def location (i : Board N) : Site 2 := ![(i.1.val : ℤ), (i.2.val : ℤ)]

def fullEdge : Edges N → Sym2 (Site 2)
  | .inl i => s(location i, ![location i 0 + 1, location i 1])
  | .inr i => s(location i, ![location i 0, location i 1 + 1])

lemma full_inj (N : ℕ) : Function.Injective (fullEdge (N := N)) := by
  have key (i j : Board N) (e : location i = location j) : i = j := by
    have a := congrFun e 0
    have b := congrFun e 1
    change (i.1.val : ℤ) = j.1.val at a
    change (i.2.val : ℤ) = j.2.val at b
    exact Prod.ext (ZMod.val_injective _ (Int.ofNat_inj.mp a))
      (ZMod.val_injective _ (Int.ofNat_inj.mp b))
  rintro (i|i) (j|j) h <;> rw [fullEdge,fullEdge,Sym2.eq_iff] at h <;>
    rcases h with ⟨e,f⟩ | ⟨e,f⟩
  all_goals try first | exact congrArg Sum.inl (key i j e) | exact congrArg Sum.inr (key i j e)
  all_goals
    have a := congrFun e 0
    have b := congrFun e 1
    have c := congrFun f 0
    have d := congrFun f 1
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at a b c d
    omega

def coor (x : Site 2) : V := (x 0, x 1)

lemma recover {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) {x : Site 2}
    (hx : x ∈ RSW.Box.rect 0 a 0 b) : location (embed N (coor x)) = x := by
  have r (z : ℤ) (l : 0 ≤ z) (u : z ≤ N) : ((z : ZMod (N+1)).val : ℤ) = z := by
    have e : ((z.toNat : ℕ) : ℤ) = z := by omega
    conv_lhs => rw [← e, Int.cast_natCast, ZMod.val_natCast_of_lt (by omega)]
    exact e
  rw [RSW.Box.mem_rect] at hx
  funext i
  fin_cases i
  · exact r (x 0) hx.1 (by omega)
  · exact r (x 1) hx.2.2.1 (by omega)

lemma seed_edge {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) {x y : Site 2}
    (hx : x ∈ RSW.Box.rect 0 a 0 b) (hy : y ∈ RSW.Box.rect 0 a 0 b)
    {ω : Sym2 (Site 2) → Bool} (h : (openSubgraph 2 ω).Adj x y) :
    Adj (expand (ω ∘ fullEdge (N := N))) (coor x) (coor y) := by
  have step {x y : Site 2} (hx : x ∈ RSW.Box.rect 0 a 0 b) (e : ω s(x,y))
      (f : (x 0 + 1 = y 0 ∧ x 1 = y 1) ∨ (x 0 = y 0 ∧ x 1 + 1 = y 1)) :
      Edge (expand (ω ∘ fullEdge (N := N))) (coor x) (coor y) := by
    rcases f with ⟨f,g⟩ | ⟨f,g⟩
    · have r : ![x 0 + 1, x 1] = y := by funext i; fin_cases i <;> assumption
      rw [show coor y = (x 0 + 1, x 1) from Prod.ext f.symm g.symm]
      apply Edge.east
      change ω (fullEdge (.inl (embed N (coor x)))) = _
      rwa [fullEdge, recover ha hb hx, r]
    · have r : ![x 0, x 1 + 1] = y := by funext i; fin_cases i <;> assumption
      rw [show coor y = (x 0, x 1 + 1) from Prod.ext f.symm g.symm]
      apply Edge.north
      change ω (fullEdge (.inr (embed N (coor x)))) = _
      rwa [fullEdge, recover ha hb hx, r]
  rw [openSubgraph_adj, hypercubicLattice_adj, Fin.sum_univ_two] at h
  by_cases f : x 0 ≤ y 0 ∧ x 1 ≤ y 1
  · exact .inl (step hx h.2 (by omega))
  · exact .inr (step hy (by rw [Sym2.eq_swap]; exact h.2) (by omega))

lemma seed_path {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (ω : Sym2 (Site 2) → Bool) (h : RSW.Box.HorizontalCrossing ω 0 a 0 b) :
    H 0 a 0 b (expand (ω ∘ fullEdge (N := N))) := by
  obtain ⟨x,y,p⟩ := h
  refine ⟨coor x, coor y, x.2.2.le, y.2.2.ge, ?_⟩
  unfold ConnectedWithin at p
  rw [SimpleGraph.reachable_iff_reflTransGen] at p
  have lift {z w : RSW.Box.rect 0 a 0 b}
      (q : Relation.ReflTransGen (openSubgraphInduce 2 ω (RSW.Box.rect 0 a 0 b)).Adj z w) :
      Path (expand (ω ∘ fullEdge (N := N))) (rect 0 a 0 b) (coor z) (coor w) := by
    induction q with
    | refl => exact .nil z.2
    | @tail i j _ e ih => exact ih.snoc (seed_edge ha hb i.2 j.2 e) j.2
  exact lift p

lemma half_mem : (1/2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num

lemma half_grid : AllH (square (1/2) half_mem) := by
  intro k hk
  obtain ⟨δ,hδ,h⟩ := rsw_box_crossing_lower k (by exact_mod_cast hk)
  refine ⟨δ,hδ,Eventually.of_forall fun n => ?_⟩
  filter_upwards [eventually_ge_atTop (k*n),eventually_ge_atTop n] with N ha hb
  let E (x : Edges N → Bool) := H 0 (↑(k*n)) 0 n (expand x)
  have bound := h n
  rw [RSW.Box.boxCrossingEvent, ← Nat.cast_mul, Int.floor_natCast, Int.toNat_natCast] at bound
  have f : criticalBondMeasure.real (RSW.Box.horizontalCrossingEvent 0 (↑(k*n)) 0 n) ≤
      criticalBondMeasure.real {ω | E (ω ∘ fullEdge)} :=
    measureReal_mono fun ω e => seed_path ha hb ω e
  apply (bound.trans f).trans_eq
  rw [square_avg]
  have a := restrict_avg (fun _ : Sym2 (Site 2) => (1/2 : ℝ≥0)) (fun _ => by norm_num)
    fullEdge (full_inj N) E
  apply a.trans
  have e : (fun _ : Edges N => edgeWeight (((1/2 : ℝ≥0) : ℝ))) = pairLaw (1/2) (1-1/2) := by
    funext i; cases i <;> norm_num [pairLaw]
  rw [e]

lemma square_swap (p : ℝ) (h : p ∈ Set.Ioo (0 : ℝ) 1) :
    (square p h).swap = square (1-p) ⟨sub_pos.mpr h.2, sub_lt_self _ h.1⟩ := by
  simp [square,Grid.swap]

lemma both {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2) :
    let G := square a ⟨ha, by linarith⟩
    AllH G ∧ AllH G.swap := by
  let q := (1/2-a)/(1-a/2)
  have f : 0 < 1-a/2 := by linarith
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) f,(div_lt_one f).mpr (by linarith)⟩
  have g : IsCriticalTri (1/2) q a := by
    rw [isCriticalTri_iff]
    have e : q * (1-a/2) = 1/2-a := div_mul_cancel₀ _ f.ne'
    linarith
  let P : Params := ⟨1/2,q,a,half_mem,hq,⟨ha,by linarith⟩,g⟩
  let Q : Params := ⟨a,q,1/2,P.hr,hq,half_mem,by
    rw [isCriticalTri_iff] at g ⊢; linarith⟩
  have hv : AllH (square (1/2) half_mem).swap := by
    rw [square_swap]
    convert half_grid using 1
    congr 1
    norm_num
  have t := P.to_tri half_grid
  have v := glue t (P.seed_tri hv)
  have h := Q.to_square v
  exact ⟨h,glue h (Q.seed_square t)⟩

lemma every_grid (p : ℝ) (h : p ∈ Set.Ioo (0 : ℝ) 1) : AllH (square p h) := by
  rcases lt_trichotomy p (1/2) with e | e | e
  · exact (both h.1 e).1
  · subst p; exact half_grid
  · have f := (both (sub_pos.mpr h.2) (by linarith)).2
    rw [square_swap] at f
    convert f using 1
    congr 1
    exact (sub_sub_cancel 1 p).symm

/-! ## Restriction to the edges of the specified box -/

section Box

variable {A B' : ℕ}

def edgeIndex (N : ℕ) : BoxEdge A B' → Edges N
  | .inl e => .inl (e.1.val, e.2.val)
  | .inr e => .inr (e.1.val, e.2.val)

lemma index_inj (ha : A ≤ N) (hb : B' ≤ N) :
    Function.Injective (edgeIndex (A := A) (B' := B') N) := by
  have f {m : ℕ} (hm : m ≤ N+1) {i j : Fin m}
      (e : (i.val : ZMod (N+1)) = j.val) : i = j := by
    have a := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at a
    exact Fin.ext a
  rintro (i|i) (j|j) e <;> simp only [edgeIndex, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, reduceCtorEq] at e ⊢
  all_goals exact Prod.ext (f (by omega) e.1) (f (by omega) e.2)

def vertex (u : V) (h : rect 0 A 0 B' u) : Fin (A+1) × Fin (B'+1) :=
  (⟨u.1.toNat, by unfold rect at h; omega⟩, ⟨u.2.toNat, by unfold rect at h; omega⟩)

lemma into_box (z : Edges N → Bool) {x y : V} (hx : rect 0 A 0 B' x) (hy : rect 0 A 0 B' y)
    (e : Edge (expand z) x y) :
    (openGraph A B' (z ∘ edgeIndex N)).Adj (vertex x hx) (vertex y hy) := by
  rw [openGraph, SimpleGraph.fromRel_adj]
  unfold rect at hx hy
  cases e with
  | @east i j h =>
    let a : Fin A := ⟨i.toNat, by omega⟩
    let b : Fin (B'+1) := ⟨j.toNat, by omega⟩
    have e : vertex (i+1,j) hy = (a.succ,b) :=
      Prod.ext (Fin.ext (by simp only [vertex,a,Fin.val_succ]; omega)) rfl
    have f : vertex (i,j) hx = (a.castSucc,b) := rfl
    rw [e,f]
    refine ⟨by simp [Fin.ext_iff],.inl (.inl ⟨(a,b),?_,rfl,rfl⟩)⟩
    have ui : (i.toNat : ZMod (N+1)) = i := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hx.1]
    have uj : (j.toNat : ZMod (N+1)) = j := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hx.2.2.1]
    change z (.inl ((i.toNat : ZMod (N+1)),j.toNat)) = _
    rw [ui,uj]; exact h
  | @north i j h =>
    let a : Fin (A+1) := ⟨i.toNat, by omega⟩
    let b : Fin B' := ⟨j.toNat, by omega⟩
    have e : vertex (i,j+1) hy = (a,b.succ) :=
      Prod.ext rfl (Fin.ext (by simp only [vertex,b,Fin.val_succ]; omega))
    have f : vertex (i,j) hx = (a,b.castSucc) := rfl
    rw [e,f]
    refine ⟨by simp [Fin.ext_iff],.inl (.inr ⟨(a,b),?_,rfl,rfl⟩)⟩
    have ui : (i.toNat : ZMod (N+1)) = i := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hx.1]
    have uj : (j.toNat : ZMod (N+1)) = j := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hx.2.2.1]
    change z (.inr ((i.toNat : ZMod (N+1)),j.toNat)) = _
    rw [ui,uj]; exact h
  | diag h => exact (Bool.false_ne_true h).elim

lemma to_box (z : Edges N → Bool) (h : H 0 A 0 B' (expand z)) :
    HasHorizontalCrossing A B' (z ∘ edgeIndex N) := by
  have lift {x y : V} (p : Path (expand z) (rect 0 A 0 B') x y) :
      (openGraph A B' (z ∘ edgeIndex N)).Reachable (vertex x p.start) (vertex y p.stop) := by
    induction p with
    | nil _ => exact .refl _
    | snoc p e hy ih =>
      apply ih.trans
      rcases e with e | e
      · exact (into_box z p.stop hy e).reachable
      · exact (into_box z hy p.stop e).reachable.symm
  obtain ⟨x,y,l,r,p⟩ := h
  have f : (vertex x p.start).1 = 0 := Fin.ext (by simp [vertex,Int.toNat_eq_zero.mpr l])
  have g : (vertex y p.stop).1 = Fin.last A := by
    apply Fin.ext
    have e := p.stop.2.1
    simp only [vertex, Fin.val_last]; omega
  refine ⟨(vertex x p.start).2,(vertex y p.stop).2,?_⟩
  rw [← f,← g]; exact lift p

variable {p : ℝ}

lemma prob_box (h : p ∈ Set.Ioo (0 : ℝ) 1) (ha : A ≤ N) (hb : B' ≤ N) :
    (square p h).pr N (H 0 A 0 B') ≤ horizontalCrossingProbability p (1-p) A B' := by
  classical
  let a : ℝ≥0 := ⟨p,h.1.le⟩
  let b : ℝ≥0 := ⟨1-p,(sub_pos.mpr h.2).le⟩
  let f : Edges N → ℝ≥0 := Sum.elim (fun _ => a) (fun _ => b)
  have hf : ∀ i, f i ≤ 1 := by
    rintro (i|i)
    · exact h.2.le
    · exact (sub_lt_self _ h.1).le
  let E := HasHorizontalCrossing A B'
  have eq : avg (pairLaw p (1-p)) (fun z : Edges N → Bool => ind (E (z ∘ edgeIndex N))) =
      horizontalCrossingProbability p (1-p) A B' := by
    have e := restrict_avg f hf _ (index_inj ha hb) E
    rw [bern_avg] at e
    have w : (fun i => edgeWeight (f i)) = pairLaw p (1-p) := by funext i; cases i <;> rfl
    rw [w] at e
    refine e.trans (sum_congr rfl fun x _ => ?_)
    change _ * ind (HasHorizontalCrossing A B' x) = _
    split
    · rename_i h'
      rw [ind_yes h',mul_one]
      exact prod_congr rfl fun i _ => by cases i <;> rfl
    · rename_i h'
      rw [ind_no h',mul_zero]
  rw [square_avg]
  refine le_trans ?_ eq.le
  apply avg_mono
  · rintro (i|i) (_|_) <;> simp only [pairLaw,Sum.elim_inl,Sum.elim_inr,edgeWeight_false,
      edgeWeight_true] <;> linarith [h.1,h.2]
  · exact fun x _ => ind_mono (to_box x)

lemma all_open (a b : ℕ) : HasHorizontalCrossing a b (fun _ => true) := by
  let G := openGraph a b fun _ => true
  have row (i : ℕ) (h : i ≤ a) : G.Reachable (0,0) (⟨i, by omega⟩,0) := by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      unfold G
      rw [openGraph,SimpleGraph.fromRel_adj]
      refine ⟨?_, .inl (.inl ⟨(⟨i,h⟩,0),rfl,rfl,rfl⟩)⟩
      simp [Fin.ext_iff]
  exact ⟨0,0,row a le_rfl⟩

lemma pos_box (h : p ∈ Set.Ioo (0 : ℝ) 1) (a b : ℕ) :
    0 < horizontalCrossingProbability p (1 - p) a b := by
  classical
  have pos (x : BoxEdge a b → Bool) : 0 < configurationWeight p (1-p) x := by
    apply prod_pos
    rintro (i | j) _ <;> dsimp <;> split <;> linarith [h.1,h.2]
  exact sum_pos' (fun x _ => ite_nonneg (pos x).le le_rfl)
    ⟨fun _ => true,mem_univ _,by rw [ite_eq_left (all_open a b)]; exact pos _⟩

end Box

lemma extend_lower (f : ℕ → ℝ) (hf : ∀ n, 0 < f n) (r : ℝ) (hr : 0 < r)
    (h : ∀ᶠ n in atTop, r ≤ f n) : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ f n := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  obtain ⟨a,ha,le⟩ := exists_min_image (range (m+1)) f (nonempty_range_iff.mpr (by omega))
  refine ⟨min r (f a),lt_min hr (hf a),fun n => ?_⟩
  rcases le_total m n with g | g
  · exact (min_le_left _ _).trans (hm n g)
  · exact (min_le_right _ _).trans (le n (mem_range.mpr (by omega)))

end

open Filter

/--
Resolved true: Grimmett and Manolescu (Theorem 1.3(a)) prove that for `p = (p_h, p_v)` in `(0, 1)²`
with `p_h + p_v = 1` the measure has the box-crossing property: for every aspect ratio `α` some `δ >
0` bounds the probability of crossing an `α N × N` box from below for all large `N`. For small `N`
the crossing probability is positive (the bottom row is open with probability `p_hᵃ`). Source: J. E.
Björnberg, in Arbeitsgemeinschaft: Percolation, Oberwolfach Reports 4 (2007), no. 48, pp. 2828-2829,
DOI 10.4171/OWR/2007/48; resolution: G. R. Grimmett and I. Manolescu, Inhomogeneous bond percolation
on square, triangular and hexagonal lattices, Ann. Probab. 41 (2013), 2990-3025, arXiv:1105.5535,
Theorem 1.3(a): critical inhomogeneous square-lattice percolation (κ = p_h + p_v - 1 = 0) has the
box-crossing property, https://arxiv.org/abs/1105.5535.
-/
public theorem anisotropicBoxCrossing_holds : anisotropicBoxCrossing := by
  intro p hp hp' k hk
  have h : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp,hp'⟩
  obtain ⟨r,hr,lower⟩ := every_grid p h k hk
  have eventual : ∀ᶠ n : ℕ in Filter.atTop,
      r ≤ horizontalCrossingProbability p (1 - p) (k * n) n := by
    filter_upwards [lower] with n hn
    obtain ⟨N,g,f,j⟩ := (hn.and ((Filter.eventually_ge_atTop (k*n)).and
      (Filter.eventually_ge_atTop n))).exists
    exact g.trans (prob_box h f j)
  obtain ⟨c,hc,hc'⟩ := extend_lower _ (fun n => pos_box h (k*n) n) r hr eventual
  exact ⟨c,hc,fun n _ => hc' n⟩

end MathlibExt.Probability.AnisotropicPercolationBoxCrossingOWR1731Problem004Wanted

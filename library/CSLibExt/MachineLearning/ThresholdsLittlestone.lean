/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.InfiniteLittlestoneTrees
public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Topology.UnitInterval
import CSLibExt.MachineLearning.LittlestoneUnion
import Mathlib.Tactic

/-!
# Thresholds: VC dimension 1, Littlestone dimension d on 2^d points, infinite on [0, 1]

A threshold labels the points below it $1$ and the others $0$. Two points are never shattered, so
the VC dimension is $1$; yet a learner that must predict online can be forced into a mistake at
every query of a binary search, so the Littlestone dimension, the optimal mistake bound, grows with
the number of points and is infinite on an interval.

**Setting.** For a map $e : X \to \mathbb{R}$ and a set $A \subseteq \mathbb{R}$ of thresholds, the
class of thresholds on $X$ is $\{x \mapsto \mathbf{1}[e(x) < a] : a \in A\}$. The three classes are
the thresholds on $\mathbb{R}$ ($e$ the identity, $A = \mathbb{R}$), on the $2^d$ points
$0, \dots, 2^d - 1$ ($A = \mathbb{R}$), and on $[0, 1]$ with $a \in [0, 1]$.

* `thresholds`: the class.
* `card_le_one_of_setShatters`, `vcDim_eq_one`: for an injective $e$, a shattered set has at most
  one point; if some threshold of $A$ lies above $e(x)$ and some at or below it, the VC dimension is
  $1$.
* `pathValue`, `hasLittlestoneTree_of_thresholds`: a class that realizes the $2^d + 1$ integer
  thresholds on the images of $2^d$ points has a Littlestone tree of depth $d$, the tree of a binary
  search.
* `vcDim_thresholds_real`: the thresholds on $\mathbb{R}$ have VC dimension $1$.
* `littlestoneDimension_thresholds_fin`: for $d \ge 1$ the thresholds on $2^d$ points have
  Littlestone dimension $d$.
* `vcDim_thresholds_unitInterval`, `littlestoneDimension_thresholds_unitInterval`: the thresholds on
  $[0, 1]$ have VC dimension $1$ and infinite Littlestone dimension.

**Reading.** On $8$ points the thresholds have Littlestone dimension $3$: a binary search asks the
point $4$, then $2$ or $6$, then an odd point, and each answer can be a mistake (tests). The PAC
learnability of the thresholds on $\mathbb{R}$ is not treated.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*,
  Cambridge University Press, 2014.
* Z. Chase, S. Moran and A. Yehudayoff, *Replicability and stability in learning*, FOCS 2023.
* N. Littlestone, *Learning quickly when irrelevant attributes abound: a new linear-threshold
  algorithm*, Machine Learning 2 (1988).
-/

@[expose] public section

namespace CSLibExt.MachineLearning.ThresholdsLittlestone

open Cslib.MachineLearning.PACLearning Cslib.MachineLearning.Littlestone
open scoped unitInterval

/-- **The class of thresholds.** For a map $e : X \to \mathbb{R}$ and a set $A$ of reals, the
concepts $x \mapsto \mathbf{1}[e(x) < a]$ for $a \in A$: the points whose image lies below the
threshold are labelled true.

Source: introduced here, as notation. -/
def thresholds {X : Type*} (e : X → ℝ) (A : Set ℝ) : ConceptClass X Bool :=
  {h | ∃ a ∈ A, ∀ x, h x = decide (e x < a)}

/-! ### VC dimension one -/

/-- **For an injective map, the thresholds shatter no two points.** If $e$ is injective and the
class of thresholds shatters a finite set $W$, then $|W| \le 1$: for $e(x) < e(y)$, no threshold
labels $y$ true and $x$ false.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press, 2014, Example 6.2. -/
theorem card_le_one_of_setShatters {X : Type*} {e : X → ℝ} (he : Function.Injective e)
    (A : Set ℝ) {W : Finset X} (hW : SetShatters (thresholds e A) ↑W) : W.card ≤ 1 := by
  by_contra hcard
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (lt_of_not_ge hcard)
  -- the larger of the two points cannot be labelled `true` alone
  wlog hlt : e x < e y generalizing x y
  · exact this y hy x hx (Ne.symm hxy)
      (lt_of_le_of_ne (not_lt.1 hlt) fun h => hxy (he h).symm)
  obtain ⟨c, ⟨a, -, hc⟩, hcW⟩ := hW {y} (by simpa using hy)
  have hy' : y ∈ c ⁻¹' {true} ∩ ↑W := by rw [hcW]; rfl
  have hx' : x ∉ c ⁻¹' {true} ∩ ↑W := by rw [hcW]; simpa using hxy
  have h1 : e y < a := by
    have := hy'.1
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hc, decide_eq_true_eq] at this
    exact this
  refine hx' ⟨?_, hx⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, hc, decide_eq_true_eq]
  exact hlt.trans h1

/-- **For an injective map and a point with thresholds of A above and at or below its image, the
thresholds have VC dimension 1.** The class has finite VC dimension, and its VC dimension is $1$:
the point is shattered, and no two points are.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press, 2014, Example 6.2. -/
theorem vcDim_eq_one {X : Type*} {e : X → ℝ} (he : Function.Injective e) (A : Set ℝ) (x : X)
    {a a' : ℝ} (ha : a ∈ A) (hxa : e x < a) (ha' : a' ∈ A) (hxa' : a' ≤ e x) :
    HasFiniteVCDim (thresholds e A) ∧ vcDim (thresholds e A) = 1 := by
  have hbound : ∀ W : Finset X, SetShatters (thresholds e A) ↑W → W.card ≤ 1 :=
    fun W hW => card_le_one_of_setShatters he A hW
  have hone : SetShatters (thresholds e A) ↑({x} : Finset X) := by
    intro W' hW'
    rcases Set.subset_singleton_iff_eq.1 (by simpa using hW') with rfl | rfl
    · refine ⟨fun z => decide (e z < a'), ⟨a', ha', fun _ => rfl⟩, ?_⟩
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        decide_eq_true_eq, Finset.coe_singleton, Set.mem_empty_iff_false, iff_false, not_and]
      rintro h rfl
      exact absurd hxa' (not_le.2 h)
    · refine ⟨fun z => decide (e z < a), ⟨a, ha, fun _ => rfl⟩, ?_⟩
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        decide_eq_true_eq, Finset.coe_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hxa, h⟩⟩
  refine ⟨hasFiniteVCDim_iff.2 ⟨1, hbound⟩, le_antisymm ?_ ?_⟩
  · exact csSup_le ⟨1, {x}, rfl, hone⟩ fun n ⟨W, hWn, hW⟩ => hWn ▸ hbound W hW
  · exact le_csSup ⟨1, fun n ⟨W, hWn, hW⟩ => hWn ▸ hbound W hW⟩ ⟨{x}, rfl, hone⟩

/-! ### A bisection tree -/

/-- **The binary value of a path.** The path $u = (u_0, \dots, u_{k-1})$ of booleans read as the
binary number $\sum_{i < k} u_i 2^{k-1-i}$, the first entry the most significant.

Source: introduced here, as notation. -/
def pathValue (u : List Bool) : ℕ := u.foldl (fun n b => 2 * n + b.toNat) 0

-- Reading further binary digits from n multiplies n by a power of 2 and adds their value.
private lemma foldl_eq (v : List Bool) (n : ℕ) :
    v.foldl (fun n b => 2 * n + b.toNat) n = n * 2 ^ v.length + pathValue v := by
  induction v generalizing n with
  | nil => simp [pathValue]
  | cons b v ih =>
    simp only [List.foldl_cons, pathValue, List.length_cons]
    rw [ih, ih (2 * 0 + b.toNat)]
    ring

-- The value of a path followed by another one.
private lemma pathValue_append (u v : List Bool) :
    pathValue (u ++ v) = pathValue u * 2 ^ v.length + pathValue v := by
  rw [pathValue, List.foldl_append, foldl_eq]
  rfl

-- A path of k turns has a value below 2 ^ k.
private lemma pathValue_lt (u : List Bool) : pathValue u < 2 ^ u.length := by
  induction u with
  | nil => simp [pathValue]
  | cons b v ih =>
    have h : pathValue (b :: v) = b.toNat * 2 ^ v.length + pathValue v := by
      simp only [pathValue, List.foldl_cons]
      rw [foldl_eq]
      simp [pathValue]
    rw [h, List.length_cons, pow_succ]
    have : b.toNat ≤ 1 := Bool.toNat_le b
    nlinarith

/-- **A class that realizes the integer thresholds on the images of 2^d points has a Littlestone
tree of depth d.** Let $\varphi$ map the points $0, \dots, 2^d - 1$ into $X$, and suppose that for
every $j \le 2^d$ some concept of $H$ labels $\varphi(k)$ by $\mathbf{1}[k < j]$. Then $H$ has a
Littlestone tree of depth $d$: the node of a path $u$ of length $k$ asks the point
$(2v + 1) 2^{d-k-1}$, with $v$ the binary value of $u$, and the path $y$ is realized by the
threshold $j = v_y 2^{d - |y|} + 1$.

Source: in substance, N. Littlestone, *Learning quickly when irrelevant attributes abound: a new
linear-threshold algorithm*, Machine Learning 2 (1988), Example 3. -/
theorem hasLittlestoneTree_of_thresholds {X : Type*} {H : ConceptClass X Bool} (d : ℕ)
    (φ : Fin (2 ^ d) → X)
    (hH : ∀ j : ℕ, j ≤ 2 ^ d → ∃ h ∈ H, ∀ k, h (φ k) = decide (k.val < j)) :
    HasLittlestoneTree H d := by
  -- the node of the path `u` asks the midpoint of its block of `2 ^ (d - |u|)` points
  have hpt : ∀ u : List Bool, u.length < d →
      (2 * pathValue u + 1) * 2 ^ (d - u.length - 1) < 2 ^ d := by
    intro u hu
    have h1 : 2 * pathValue u + 1 < 2 ^ (u.length + 1) := by
      have := pathValue_lt u
      rw [pow_succ]
      omega
    calc (2 * pathValue u + 1) * 2 ^ (d - u.length - 1)
        < 2 ^ (u.length + 1) * 2 ^ (d - u.length - 1) :=
          Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 2 ^ d := by rw [← pow_add]; congr 1; omega
  refine ⟨fun u => φ ⟨(2 * pathValue u.1 + 1) * 2 ^ (d - u.1.length - 1),
    hpt u.1 (by exact_mod_cast u.2)⟩, fun y hy => ?_⟩
  have hL : y.length ≤ d := by exact_mod_cast hy
  -- the threshold just above the block of the path `y`
  have hj : pathValue y * 2 ^ (d - y.length) + 1 ≤ 2 ^ d := by
    have h1 : pathValue y + 1 ≤ 2 ^ y.length := pathValue_lt y
    have h2 : 2 ^ y.length * 2 ^ (d - y.length) = 2 ^ d := by
      rw [← pow_add]; congr 1; omega
    have h3 : 1 ≤ 2 ^ (d - y.length) := Nat.one_le_two_pow
    nlinarith
  obtain ⟨h, hh, hval⟩ := hH _ hj
  refine ⟨h, hh, fun i => ?_⟩
  rw [hval]
  simp only [List.length_take_of_le i.isLt.le]
  -- write the value of `y` through its first `i + 1` entries
  set P := pathValue (y.take i.val)
  set R := pathValue (y.drop (i.val + 1))
  set M := 2 ^ (y.length - (i.val + 1))
  set Q := 2 ^ (d - y.length)
  have hsplit : pathValue y = pathValue (y.take (i.val + 1)) * M + R := by
    conv_lhs => rw [← List.take_append_drop (i.val + 1) y]
    rw [pathValue_append, List.length_drop]
  have htake : pathValue (y.take (i.val + 1)) = 2 * P + (y[i.val]).toNat := by
    rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some,
      pathValue_append]
    simp only [pathValue, P, List.length_singleton, pow_one, List.foldl_cons, List.foldl_nil]
    ring
  have hR : R < M := by
    have := pathValue_lt (y.drop (i.val + 1))
    rwa [List.length_drop] at this
  have hQ : 1 ≤ Q := Nat.one_le_two_pow
  have hpow : 2 ^ (d - i.val - 1) = M * Q := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, hsplit, htake]
  cases y[i.val] with
  | true =>
    simp only [Bool.toNat_true, decide_eq_true_eq]
    nlinarith
  | false =>
    simp only [Bool.toNat_false, add_zero, decide_eq_false_iff_not, not_lt]
    nlinarith

/-! ### The three classes -/

/-- **The thresholds on ℝ have VC dimension 1.**

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press, 2014, Example 6.2. -/
theorem vcDim_thresholds_real :
    HasFiniteVCDim (thresholds id Set.univ) ∧ vcDim (thresholds id Set.univ) = 1 :=
  vcDim_eq_one Function.injective_id Set.univ 0 (Set.mem_univ 1) (by norm_num)
    (Set.mem_univ 0) le_rfl

-- On `2 ^ d` points, a threshold `a` acts as the integer threshold `min ⌈a⌉₊ (2 ^ d)`.
private lemma thresholds_fin_subset (d : ℕ) :
    thresholds (fun k : Fin (2 ^ d) => (k : ℝ)) Set.univ ⊆
      ↑((Finset.range (2 ^ d + 1)).image fun j (k : Fin (2 ^ d)) => decide (k.val < j)) := by
  rintro h ⟨a, -, ha⟩
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨min ⌈a⌉₊ (2 ^ d), ?_, ?_⟩)
  · exact Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _))
  · funext k
    rw [ha k]
    have hk : k.val < 2 ^ d := k.isLt
    simp only [lt_min_iff, hk, and_true, Nat.lt_ceil]

/-- **For d ≥ 1, the thresholds on 2^d points have Littlestone dimension d.** On the points
$0, \dots, 2^d - 1$ of $\mathbb{R}$ the $2^d + 1$ thresholds give a class of Littlestone dimension
at most $\lfloor \log_2 (2^d + 1) \rfloor = d$, and the tree of a binary search has depth $d$.

Source: in substance, Z. Chase, S. Moran and A. Yehudayoff, *Replicability and stability in
learning*, FOCS 2023, Theorem 5; N. Littlestone, *Learning quickly when irrelevant attributes
abound: a new linear-threshold algorithm*, Machine Learning 2 (1988), Example 3. -/
theorem littlestoneDimension_thresholds_fin {d : ℕ} (hd : 1 ≤ d) :
    littlestoneDimension (thresholds (fun k : Fin (2 ^ d) => (k : ℝ)) Set.univ) = d := by
  set H := thresholds (fun k : Fin (2 ^ d) => (k : ℝ)) Set.univ
  have hfin : H.Finite := (Finset.finite_toSet _).subset (thresholds_fin_subset d)
  refine le_antisymm ?_ ?_
  · refine (littlestoneDimension_le_log_ncard hfin).trans ?_
    have hcard : H.ncard ≤ 2 ^ d + 1 := by
      refine (Set.ncard_le_ncard (thresholds_fin_subset d) (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset]
      exact Finset.card_image_le.trans (by simp)
    have hlog : Nat.log 2 (2 ^ d + 1) = d := by
      refine Nat.log_eq_of_pow_le_of_lt_pow (by omega) ?_
      have : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      rw [pow_succ]
      omega
    exact_mod_cast (Nat.log_mono_right hcard).trans hlog.le
  · refine le_sSup ⟨d, rfl, hasLittlestoneTree_of_thresholds d id fun j _ => ?_⟩
    exact ⟨_, ⟨j, Set.mem_univ _, fun _ => rfl⟩, fun k => by simp⟩

/-- **The thresholds on [0, 1] with thresholds in [0, 1] have VC dimension 1.**

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press, 2014, Example 21.4. -/
theorem vcDim_thresholds_unitInterval :
    HasFiniteVCDim (thresholds (fun x : I => (x : ℝ)) (Set.Icc 0 1)) ∧
      vcDim (thresholds (fun x : I => (x : ℝ)) (Set.Icc 0 1)) = 1 :=
  vcDim_eq_one Subtype.val_injective _ ⟨1 / 2, by norm_num, by norm_num⟩
    (a := 1) ⟨by norm_num, le_rfl⟩ (by norm_num) (a' := 0) ⟨le_rfl, by norm_num⟩ (by norm_num)

/-- **The thresholds on [0, 1] with thresholds in [0, 1] have infinite Littlestone dimension.** For
every $d$ the points $(2k + 1)/2^{d+1}$ and the thresholds $j/2^d$ give a Littlestone tree of depth
$d$.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press, 2014, Example 21.4. -/
theorem littlestoneDimension_thresholds_unitInterval :
    littlestoneDimension (thresholds (fun x : I => (x : ℝ)) (Set.Icc 0 1)) = ⊤ := by
  refine ENat.eq_top_iff_forall_ge.2 fun d => le_sSup ⟨d, rfl, ?_⟩
  -- the point `k` goes to `(2 k + 1) / 2 ^ (d + 1)` and the threshold `j` to `j / 2 ^ d`
  have h2 : (0 : ℝ) < 2 ^ d := by positivity
  have hφ : ∀ k : Fin (2 ^ d), ((2 * k.val + 1 : ℕ) : ℝ) / 2 ^ (d + 1) ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    have : 2 * k.val + 1 ≤ 2 ^ (d + 1) := by have := k.isLt; rw [pow_succ]; omega
    exact_mod_cast this
  refine hasLittlestoneTree_of_thresholds d (fun k => ⟨_, hφ k⟩) fun j hj => ?_
  refine ⟨_, ⟨(j : ℝ) / 2 ^ d, ⟨by positivity, (div_le_one h2).2 (by exact_mod_cast hj)⟩,
    fun _ => rfl⟩, fun k => ?_⟩
  congr 1
  rw [eq_iff_iff]
  change ((2 * k.val + 1 : ℕ) : ℝ) / 2 ^ (d + 1) < (j : ℝ) / 2 ^ d ↔ k.val < j
  rw [pow_succ, div_lt_div_iff₀ (by positivity) h2]
  constructor
  · intro h
    have : ((2 * k.val + 1 : ℕ) : ℝ) < 2 * j := by nlinarith
    have : 2 * k.val + 1 < 2 * j := by exact_mod_cast this
    omega
  · intro h
    have : 2 * k.val + 1 < 2 * j := by omega
    have : ((2 * k.val + 1 : ℕ) : ℝ) < 2 * j := by exact_mod_cast this
    nlinarith

end CSLibExt.MachineLearning.ThresholdsLittlestone

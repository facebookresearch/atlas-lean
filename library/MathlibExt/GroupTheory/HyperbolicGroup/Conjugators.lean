/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import MathlibExt.GroupTheory.HyperbolicGroup
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Transfer
import Mathlib.Topology.MetricSpace.IsometricSMul
import MathlibExt.GroupTheory.GroupGrowthGenerators
import MathlibExt.GroupTheory.HyperbolicGroup.Internal.Segments

/-!
# Simultaneous conjugacy in hyperbolic groups

`Group.Generators.exists_linear_bound` bounds the distance between two conjugators modulo
the common centralizer. `Group.Generators.finite_centralizer_test` and
`Group.Generators.finite_conjugator_test` give finite tests in ultrapowers over `ℕ`.
-/

open Metric Metric.Hyperbolic.Internal Group.Generators.Internal
open Set hiding center mem_center_iff

/-! ### Displacement of powers along a segment -/

namespace Metric.IsDeltaHyperbolic

variable {X H : Type*} [PseudoMetricSpace X] [Group H] [MulAction H X] [IsIsometricSMul H X]
  {δ ε : ℝ} {p q m z : X}

/-- If an element of an isometric action moves a point by at most `ε`, its `n`th power moves
that point by at most `n * ε`. -/
private theorem dist_pow_smul_le (f : H) (hp : dist p (f • p) ≤ ε) (n : ℕ) :
    dist p ((f ^ n) • p) ≤ n * ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_smul, Nat.cast_succ, add_mul, one_mul]
    refine (dist_triangle p ((f ^ n) • p) _).trans (add_le_add ih ?_)
    rwa [dist_smul]

/-- In a `δ`-hyperbolic space with an isometric group action, let `w` move `p` and `q` by at
most `ε`. Suppose neither `w` nor its inverse brings `q` closer to `p`. Then `w` has absolute
slide at most `6δ` at a point `m` on the segment with both distances larger than `ε + 2δ`. -/
private theorem abs_slide_le_of_minimal (h : IsDeltaHyperbolic X δ) (w : H)
    (hp : dist p (w • p) ≤ ε) (hq : dist q (w • q) ≤ ε)
    (hmin : dist p q ≤ dist p (w • q)) (hmin' : dist p q ≤ dist (w • p) q)
    (hm : dist p m + dist m q = dist p q) (hmp : ε + 2 * δ < dist p m)
    (hmq : ε + 2 * δ < dist m q) :
    |dist p (w • m) - dist p m| ≤ 6 * δ := by
  have hδ := h.nonneg
  have near : gromovProduct m p q ≤ 0 := by
    rw [gromovProduct_eq, dist_comm m p]; linarith
  have hn := near_smul h w hp hq near (by rw [dist_comm]; linarith) (by linarith)
  rw [gromovProduct_eq, dist_comm (w • m) p] at hn
  have h₁ := dist_triangle p (w • m) (w • q)
  have h₂ := dist_triangle (w • p) (w • m) q
  rw [dist_smul] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

/-- In a `δ`-hyperbolic space with an isometric group action, if the first `n` powers of `f`
move `p` and `q` by at most `ε`, then the signed slide of the `n`th power at `m` differs from
`n` times the slide of `f` at `z` by at most `6 n δ`. Here `m` and `z` lie in that order between
`p` and `q`, with the indicated lower bounds on the three gaps. -/
private theorem abs_slide_pow_sub_le (h : IsDeltaHyperbolic X δ) (f : H) (n : ℕ)
    (hp : ∀ j ≤ n, dist p ((f ^ j) • p) ≤ ε) (hq : ∀ j ≤ n, dist q ((f ^ j) • q) ≤ ε)
    (hm : dist p m + dist m q = dist p q) (hz : dist p z + dist z q = dist p q)
    (hmp : 5 * ε + 20 * δ < dist p m) (hzq : 5 * ε + 20 * δ < dist z q)
    (hgap : 8 * ε + 20 * δ < dist p z - dist p m) :
    |dist p ((f ^ n) • m) - dist p m - n * (dist p (f • z) - dist p z)| ≤ n * (6 * δ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hδ := h.nonneg
    have hε : 0 ≤ ε := dist_nonneg.trans (hp 0 (Nat.zero_le _))
    have hf : dist p (f • p) ≤ ε := by simpa using hp 1 (by omega)
    have hf' : dist q (f • q) ≤ ε := by simpa using hq 1 (by omega)
    have hnm : gromovProduct m p q ≤ 0 := by rw [gromovProduct_eq, dist_comm m p]; linarith
    have hnz : gromovProduct z p q ≤ 0 := by rw [gromovProduct_eq, dist_comm z p]; linarith
    have hnear : ∀ i ≤ n + 1, gromovProduct ((f ^ i) • m) p q ≤ 2 * δ := by
      intro i hi
      simpa using near_smul h (f ^ i) (hp i hi) (hq i hi) hnm
        (by rw [dist_comm]; linarith) (by linarith)
    have hnearZ : gromovProduct (f • z) p q ≤ 2 * δ := by
      simpa using near_smul h f hf hf' hnz (by rw [dist_comm]; linarith) (by linarith)
    have hd := abs_le.mp (abs_dist_smul_sub_le (f ^ n) (hp n (by omega)) m)
    have ha := hnear (n + 1) le_rfl
    rw [pow_succ', mul_smul] at ha ⊢
    have hx := abs_slide_sub_slide_le h f hf (hnear n (by omega)) (hnz.trans (by linarith)) ha
      hnearZ le_rfl (by linarith)
    have hi := ih (fun j hj => hp j (by omega)) (fun j hj => hq j (by omega))
    rw [Nat.cast_succ, abs_le]
    rw [abs_le] at hx hi
    constructor <;> linarith

/-- In a `δ`-hyperbolic space with an isometric group action, suppose all powers of `f` from
zero through a positive `n` move `p` and `q` by at most `ε`, and neither the `n`th power nor its
inverse brings `q` closer to `p`. If `m` and `z` are between `p` and `q` with the indicated
lower bounds on the gaps, `f` moves `m` by at most `24δ`. -/
private theorem dist_smul_le_of_minimal_pow (h : IsDeltaHyperbolic X δ) (f : H) {n : ℕ} (hn : 0 < n)
    (hp : ∀ j ≤ n, dist p ((f ^ j) • p) ≤ ε) (hq : ∀ j ≤ n, dist q ((f ^ j) • q) ≤ ε)
    (hmin : dist p q ≤ dist p ((f ^ n) • q)) (hmin' : dist p q ≤ dist ((f ^ n) • p) q)
    (hm : dist p m + dist m q = dist p q) (hz : dist p z + dist z q = dist p q)
    (hmp : 5 * ε + 20 * δ < dist p m) (hzq : 5 * ε + 20 * δ < dist z q)
    (hgap : 8 * ε + 20 * δ < dist p z - dist p m) : dist m (f • m) ≤ 24 * δ := by
  have hδ := h.nonneg
  have hε : 0 ≤ ε := dist_nonneg.trans (hp 0 (Nat.zero_le _))
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha := h.abs_slide_le_of_minimal (f ^ n) (hp n le_rfl) (hq n le_rfl) hmin hmin' hm
    (by linarith) (by linarith)
  have hb := h.abs_slide_pow_sub_le f n hp hq hm hz hmp hzq hgap
  have hc := h.abs_slide_pow_sub_le f 1 (fun j hj => hp j (hj.trans hn))
    (fun j hj => hq j (hj.trans hn)) hm hz hmp hzq hgap
  rw [abs_le] at ha hb
  rw [pow_one, Nat.cast_one, abs_le] at hc
  have hs : |dist p (f • z) - dist p z| ≤ 12 * δ := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < n)
    have ht : (n : ℝ) * (6 * δ) ≥ 6 * δ := le_mul_of_one_le_left (by positivity) hn'
    rcases abs_cases (dist p (f • z) - dist p z) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have hf : dist p (f • p) ≤ ε := by simpa using hp 1 hn
  have hf' : dist q (f • q) ≤ ε := by simpa using hq 1 hn
  have hnm : gromovProduct m p q ≤ 0 := by rw [gromovProduct_eq, dist_comm m p]; linarith
  have hn' := near_smul h f hf hf' hnm (by rw [dist_comm]; linarith) (by linarith)
  refine (dist_le_of_near h (hnm.trans (by linarith)) hn').trans ?_
  rw [abs_le] at hs
  have ht : |dist p m - dist p (f • m)| ≤ 18 * δ := by rw [abs_le]; constructor <;> linarith
  linarith

end Metric.IsDeltaHyperbolic

namespace Group.Generators

/-! ### Short conjugators -/

section

variable {G : Type*} [Group G]

/-- A bound on the size of a subset of a group from the values taken by a function on it and
from a set containing each difference of two elements with equal values. -/
private theorem encard_le_mul_of_fibres {α : Type*} {A B : Set G} {C : Set α} (f : G → α)
    (hC : MapsTo f A C) (hB : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x⁻¹ * y ∈ B) :
    A.encard ≤ C.encard * B.encard := by
  classical
  let r := Function.invFunOn f A
  rw [← encard_prod]
  refine encard_le_encard_of_injOn (f := fun x => (f x, (r (f x))⁻¹ * x)) ?_ ?_
  · intro x hx
    exact ⟨hC hx, hB _ (Function.invFunOn_apply_mem hx) x hx
      (Function.invFunOn_apply_eq hx)⟩
  · intro x _ y _ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    rw [h₁] at h₂
    exact mul_left_cancel h₂

/-- If two elements have the same commutator with `g`, then their difference commutes with `g`. -/
private theorem commute_inv_mul_of_commutator_eq {a b g : G}
    (h : a * g * a⁻¹ * g⁻¹ = b * g * b⁻¹ * g⁻¹) : Commute (a⁻¹ * b) g := by
  have h' := mul_right_cancel h
  change a⁻¹ * b * g = g * (a⁻¹ * b)
  calc
    _ = a⁻¹ * (b * g * b⁻¹) * b := by group
    _ = _ := by rw [← h']; group

end

/-- Order the two indices supplied by the pigeonhole principle. -/
private theorem collision {Y : Type*} [Finite Y] {N : ℕ} (h : Nat.card Y = N)
    (f : Fin (N + 1) → Y) : ∃ i j, i < j ∧ f i = f j := by
  let _ := Fintype.ofFinite Y
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, h]; exact Nat.lt_succ_self _)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, j, hlt, he⟩
  · exact ⟨j, i, hgt, he.symm⟩

section LinearBound

variable {Γ J ι : Type*} {δ ε R : ℝ}

/-- Suppose a fixed injection maps the commutators of the first `N + 1` powers of `a`, starting
with `1`, with the entries of a finite tuple `f` into a finite set `S`, where `N` counts the
`J`-tuples from `S`. Some positive power up to `N` then centralizes every entry. -/
private theorem exists_pow_commute [Group Γ] [Finite J] (a : Γ) (f : J → Γ)
    {S : Set Γ} (hS : S.Finite)
    {N : ℕ} (hN : Nat.card (J → S) = N) {b : Γ → Γ} (hb : Function.Injective b)
    (hc : ∀ i ≤ N, ∀ j, b (a ^ i * f j * (a ^ i)⁻¹ * (f j)⁻¹) ∈ S) :
    ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ ∀ j, Commute (a ^ n) (f j) := by
  have : Finite S := hS.to_subtype
  let c : Fin (N + 1) → J → S := fun i j => ⟨_, hc i (by omega) j⟩
  obtain ⟨i, k, hik, he⟩ := collision hN c
  refine ⟨k.val - i.val, by omega, by omega, fun j => ?_⟩
  have he' : a ^ i.val * f j * (a ^ i.val)⁻¹ * (f j)⁻¹ =
      a ^ k.val * f j * (a ^ k.val)⁻¹ * (f j)⁻¹ := hb (congrArg Subtype.val (congrFun he j))
  have hpow : (a ^ i.val)⁻¹ * a ^ k.val = a ^ (k.val - i.val) := by
    rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le (by omega)]
  rw [← hpow]
  exact commute_inv_mul_of_commutator_eq he'

section Normed

variable [NormedGroup Γ]

/-- If the entries of a finite tuple `f` displace `p,q` by at most `R ≥ 0` in a hyperbolic
normed group and `p,q` already minimize the distance modulo its centralizer, then all entries
move `m` by at most `24δ`. Here `m,z` lie between `p,q` with the three indicated lower bounds
on gaps, `ε` dominates `(N+1)R`, and `N` counts `J`-tuples in a finite set `S` containing
the ball of radius `100δ` about the identity. -/
private theorem dist_le_of_minimal [Finite J] (h : IsDeltaHyperbolic Γ δ) (f : J → Γ)
    {p q m z : Γ} (hp : ∀ j, dist p (f j • p) ≤ R) (hq : ∀ j, dist q (f j • q) ≤ R)
    (hmin : ∀ w : Γ, (∀ j, Commute w (f j)) → dist p q ≤ dist p (w • q))
    {S : Set Γ} (hS : S.Finite) (hs : ∀ w : Γ, ‖w‖ ≤ 100 * δ → w ∈ S)
    {N : ℕ} (hN : Nat.card (J → S) = N) (hr : 0 ≤ R) (he : ((N : ℝ) + 1) * R ≤ ε)
    (hm : dist p m + dist m q = dist p q) (hz : dist p z + dist z q = dist p q)
    (hmp : 5 * ε + 20 * δ < dist p m) (hzq : 5 * ε + 20 * δ < dist z q)
    (hgap : 8 * ε + 20 * δ < dist p z - dist p m) : ∀ j, dist m (f j • m) ≤ 24 * δ := by
  intro j
  have heR : R ≤ ε := (le_mul_of_one_le_left hr (by simp : (1 : ℝ) ≤ (N : ℝ) + 1)).trans he
  have key : ∀ x : Γ, dist x (f j • x) ≤ R → ∀ i ≤ N, dist x ((f j ^ i) • x) ≤ ε := by
    intro x hx i hi
    refine (IsDeltaHyperbolic.dist_pow_smul_le _ hx i).trans
      ((mul_le_mul_of_nonneg_right ?_ hr).trans he)
    exact (Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right zero_le_one)
  have hpp := key p (hp j)
  have hqq := key q (hq j)
  have hi : Function.Injective (fun x : Γ => m⁻¹ * x * m) := by
    intro x y heq; simpa using heq
  obtain ⟨n, hn, hnN, hcomm⟩ := exists_pow_commute (f j) f hS hN hi fun i hle k => hs _ (by
    rw [mul_assoc, ← dist_eq_norm_inv_mul]
    exact dist_commutator_smul_le h _ _ (hpp i hle) (hqq i hle) ((hp k).trans heR)
      ((hq k).trans heR) hm hz hmp hzq hgap)
  apply h.dist_smul_le_of_minimal_pow _ hn (fun i hi => hpp i (hi.trans hnN))
    (fun i hi => hqq i (hi.trans hnN)) (hmin _ hcomm) _ hm hz hmp hzq hgap
  rw [← dist_smul (f j ^ n)⁻¹ ((f j ^ n) • p) q, inv_smul_smul]
  exact hmin _ fun k => (hcomm k).inv_left

/-- In a normed group, suppose `q` minimizes distance to `p` in its orbit under the centralizer of
the tuple `f`. If `y` lies between `p` and `q` and `x⁻¹ * f j * x = y⁻¹ * f j * y` for every `j`,
then `dist p y ≤ dist p x`. -/
private theorem eq_of_conj_eq (f : J → Γ) {p q x y : Γ}
    (hmin : ∀ w : Γ, (∀ j, Commute w (f j)) → dist p q ≤ dist p (w • q))
    (hy : dist p y + dist y q = dist p q)
    (hxy : ∀ j, x⁻¹ * f j * x = y⁻¹ * f j * y) : dist p y ≤ dist p x := by
  have hc : ∀ j, Commute (x * y⁻¹) (f j) := by
    intro j
    change x * y⁻¹ * f j = f j * (x * y⁻¹)
    calc
      _ = x * (y⁻¹ * f j * y) * y⁻¹ := by group
      _ = _ := by rw [← hxy]; group
  have hq := hmin _ hc
  have h₁ : dist x ((x * y⁻¹) • q) = dist y q := by
    calc
      _ = dist ((x * y⁻¹) • y) ((x * y⁻¹) • q) := by simp [smul_eq_mul, mul_assoc]
      _ = _ := dist_smul _ _ _
  linarith [dist_triangle p x ((x * y⁻¹) • q)]

/-- For a hyperbolic normed group with unit chains, two points moved at most `R ≥ 0` by a
finite tuple are at distance at most `18 (N+1) R + 60δ + N + 3` when the distance is minimal
modulo the common centralizer. Here `N` counts tuples from a finite set `S` containing the ball
of radius `100δ` about the identity. -/
private theorem dist_bound [Finite J] (h : IsDeltaHyperbolic Γ δ) (hch : HasUnitChains Γ)
    (f : J → Γ) {p q : Γ} (hp : ∀ j, dist p (f j • p) ≤ R) (hq : ∀ j, dist q (f j • q) ≤ R)
    (hmin : ∀ w : Γ, (∀ j, Commute w (f j)) → dist p q ≤ dist p (w • q))
    {S : Set Γ} (hS : S.Finite) (hs : ∀ w : Γ, ‖w‖ ≤ 100 * δ → w ∈ S)
    {N : ℕ} (hN : Nat.card (J → S) = N) (hr : 0 ≤ R) :
    dist p q ≤ 18 * (N + 1 : ℝ) * R + 60 * δ + N + 3 := by
  have hδ := h.nonneg
  let ε := (N + 1 : ℝ) * R
  have hε : 0 ≤ ε := by unfold ε; positivity
  let r := ⌊5 * ε + 20 * δ⌋₊ + 1
  let d := ⌊8 * ε + 20 * δ⌋₊ + 1
  let z := r + N + d
  have hr' : 5 * ε + 20 * δ < r := by simpa [r] using Nat.lt_floor_add_one (5 * ε + 20 * δ)
  have hd : 8 * ε + 20 * δ < d := by simpa [d] using Nat.lt_floor_add_one (8 * ε + 20 * δ)
  obtain ⟨n, c, h₀, hₙ, hc⟩ := hch p q
  have hl : ∀ i ≤ n, dist p (c i) = i := by
    intro i hi
    rw [← h₀, hc 0 (Nat.zero_le _) i hi]; simp
  have ht : ∀ i ≤ n, dist (c i) q = n - (i : ℝ) := by
    intro i hi
    rw [← hₙ, hc i hi n le_rfl, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hi))]
  have hn : dist p q = n := hₙ ▸ hl n le_rfl
  have hb : ∀ i ≤ n, dist p (c i) + dist (c i) q = dist p q := by
    intro i hi
    rw [hl i hi, ht i hi, hn]; ring
  by_contra! hgt
  have hlong : z + r ≤ n := by
    have hr₁ := Nat.floor_le (by positivity : 0 ≤ 5 * ε + 20 * δ)
    have hd₁ := Nat.floor_le (by positivity : 0 ≤ 8 * ε + 20 * δ)
    rw [← Nat.cast_le (α := ℝ)]
    unfold z r d
    push_cast
    unfold ε at *
    linarith
  have hmid (i : Fin (N + 1)) : r + i.val ≤ n := by unfold z at hlong; omega
  have hz : z ≤ n := by omega
  have hshort (i : Fin (N + 1)) (j : J) : (c (r + i.val))⁻¹ * f j * c (r + i.val) ∈ S := by
    apply hs
    rw [mul_assoc, ← dist_eq_norm_inv_mul]
    have hm := hmid i
    refine le_trans (dist_le_of_minimal h f hp hq hmin hS hs hN hr (ε := ε) le_rfl
      (hb _ hm) (hb _ hz) ?_ ?_ ?_ j) (by linarith)
    · rw [hl _ hm, Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
    · rw [ht _ hz]
      have hd' : (z : ℝ) + r ≤ n := by exact_mod_cast hlong
      linarith
    · rw [hl _ hz, hl _ hm]
      have hle : (r : ℝ) + i.val + d ≤ z := by
        exact_mod_cast (show r + i.val + d ≤ z by unfold z; omega)
      push_cast
      linarith
  have : Finite S := hS.to_subtype
  let colour : Fin (N + 1) → J → S := fun i j => ⟨_, hshort i j⟩
  obtain ⟨i, j, hij, he⟩ := collision hN colour
  have hle := eq_of_conj_eq f (x := c (r + i.val)) hmin (hb _ (hmid j))
    fun k => congrArg Subtype.val (congrFun he k)
  rw [hl _ (hmid j), hl _ (hmid i), Nat.cast_le] at hle
  omega

end Normed

variable [Group Γ] (P : Group.Generators Γ ι)

/-- **Linear simultaneous-conjugator bound modulo the centralizer.** Suppose the word metric
of a finite generating family `P` of a group `Γ` is `δ`-hyperbolic. For each finite index type
`J` there is a real `C > 0` such that for any `f : J → Γ`, `p q : Γ` and real `R ≥ 0`, if
`p⁻¹ * f j * p` and `q⁻¹ * f j * q` have word length at most `R` for all `j`, then there is
`w` commuting with every `f j` such that `p⁻¹ * w * q` has word length at most `C * (R + 1)`.

For background on conjugacy in hyperbolic groups, see M. R. Bridson and A. Haefliger,
*Metric Spaces of Non-Positive Curvature*, III.Γ.2. The simultaneous bound in this form
is formalized here. -/
public theorem exists_linear_bound [Finite ι] (J : Type*) [Finite J]
    (h : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : J → Γ) (p q : Γ) (R : ℝ), 0 ≤ R →
      (∀ j, (P.wordLength (p⁻¹ * f j * p) : ℝ) ≤ R) →
      (∀ j, (P.wordLength (q⁻¹ * f j * q) : ℝ) ≤ R) →
      ∃ w : Γ, (∀ j, Commute w (f j)) ∧ (P.wordLength (p⁻¹ * w * q) : ℝ) ≤ C * (R + 1) := by
  let _ := P.normedGroup
  have hδ := h.nonneg
  let S := {w : Γ | P.wordLength w ≤ ⌊100 * δ⌋₊}
  let N := Nat.card (J → S)
  let C : ℝ := 18 * (N + 1 : ℝ) + 60 * δ + N + 3
  refine ⟨C, by unfold C; positivity, fun f p q R hr hp hq => ?_⟩
  have hdist : ∀ x y w : Γ, dist x (w • y) = (P.wordLength (x⁻¹ * w * y) : ℝ) := by
    intro x y w
    rw [smul_eq_mul, dist_eq_norm_inv_mul, ← mul_assoc]; rfl
  let D : Set ℕ := {r | ∃ w : Γ, (∀ j, Commute w (f j)) ∧ P.wordLength (p⁻¹ * w * q) = r}
  have hD : D.Nonempty := ⟨_, 1, fun _ => Commute.one_left _, rfl⟩
  obtain ⟨w, hw, he⟩ := Nat.sInf_mem hD
  refine ⟨w, hw, ?_⟩
  rw [← hdist]
  have hm : ∀ y : Γ, (∀ j, Commute y (f j)) → dist p (w • q) ≤ dist p (y • w • q) := by
    intro y hy
    rw [← mul_smul, hdist, hdist, he, Nat.cast_le]
    exact Nat.sInf_le ⟨y * w, fun j => (hy j).mul_left (hw j), rfl⟩
  have hp' : ∀ j, dist p (f j • p) ≤ R := fun j => (hdist p p (f j)).trans_le (hp j)
  have hq' : ∀ j, dist (w • q) (f j • w • q) ≤ R := by
    intro j
    rw [← mul_smul, ← (hw j).eq, mul_smul, dist_smul, hdist]
    exact hq j
  have hS : S.Finite := Set.finite_coe_iff.mp (P.finite_wordLength_le _)
  have hs : ∀ y : Γ, ‖y‖ ≤ 100 * δ → y ∈ S := fun _ hy => Nat.le_floor hy
  refine (dist_bound h (hasUnitChains P) f hp' hq' hm hS hs (N := N) rfl hr).trans ?_
  unfold C
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hr]

end LinearBound

/-! ### Counting elements of subgroups with infinite centralizer -/

/-- If every family of `n + 1` elements from a set has a repetition, the set has at most `n`
elements. -/
private theorem encard_le_of_collisions {α : Type*} {A : Set α} {n : ℕ}
    (h : ∀ f : Fin (n + 1) → α, (∀ i, f i ∈ A) → ∃ i j, i ≠ j ∧ f i = f j) :
    A.encard ≤ n := by
  by_contra! ht
  have hl : ((n + 1 : ℕ) : ℕ∞) ≤ A.encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt ht
  obtain ⟨f, hf, hi⟩ := (Set.le_encard_iff_exists_fin_injective A _).mp hl
  obtain ⟨i, j, hij, he⟩ := h f hf
  exact hij (hi he)

section Geometry

variable {Γ : Type*} [NormedGroup Γ] {δ : ℝ}

/-- In a normed group with bounded sets of finite cardinality and unit chains, an infinite
centralizer supplies segments of arbitrary length moved little by a prescribed bounded part of
the group it centralizes. -/
private theorem central_segment (hch : HasUnitChains Γ)
    (hf : ∀ R : ℝ, {g : Γ | ‖g‖ ≤ R}.Finite) {A : Subgroup Γ}
    (ha : (Subgroup.centralizer (A : Set Γ) : Set Γ).Infinite) {R : ℝ} (hR : 0 ≤ R) :
    ∃ q m z : Γ, (∀ g ∈ A, dist q (g • q) = ‖g‖) ∧
      dist 1 m + dist m q = dist 1 q ∧ dist 1 z + dist z q = dist 1 q ∧
      5 * R + 20 * δ < dist 1 m ∧ 5 * R + 20 * δ < dist z q ∧
      8 * R + 20 * δ < dist 1 z - dist 1 m := by
  let r := ⌊8 * R + 20 * δ⌋₊ + 1
  have hr : 8 * R + 20 * δ < (r : ℝ) := by simpa [r] using Nat.lt_floor_add_one (8 * R + 20 * δ)
  obtain ⟨q, hq, hn⟩ := Set.not_subset.mp (fun h => ha ((hf (3 * r)).subset h))
  have hq' : 3 * (r : ℝ) < ‖q‖ := lt_of_not_ge hn
  obtain ⟨n, c, h₀, hₙ, hc⟩ := hch 1 q
  have hd : ∀ i ≤ n, dist 1 (c i) = i := fun i hi => by
    rw [← h₀, hc 0 (Nat.zero_le n) i hi]; simp
  have hqₙ : dist 1 q = n := hₙ ▸ hd n le_rfl
  rw [← dist_one_left, hqₙ] at hq'
  have hnn : 3 * r < n := by exact_mod_cast hq'
  have he : ∀ i ≤ n, dist (c i) q = n - (i : ℝ) := fun i hi => by
    rw [← hₙ, hc i hi n le_rfl, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hi))]
  refine ⟨q, c r, c (2 * r), ?_, ?_⟩
  · intro g hg
    have hcomm : g * q = q * g := Subgroup.mem_centralizer_iff.mp hq g hg
    rw [smul_eq_mul, hcomm, dist_eq_norm_inv_mul, inv_mul_cancel_left]
  · have h₁ : r ≤ n := by omega
    have h₂ : 2 * r ≤ n := by omega
    rw [hd r h₁, he r h₁, hd _ h₂, he _ h₂, hqₙ]
    push_cast; constructor <;> [linarith; repeat' first | constructor | linarith]

/-- Control torsion in a subgroup with infinite centralizer. -/
private theorem finite_torsion_of_infinite_centralizer (h : IsDeltaHyperbolic Γ δ)
    (hch : HasUnitChains Γ) (hf : ∀ R : ℝ, {g : Γ | ‖g‖ ≤ R}.Finite)
    {A : Subgroup Γ} (ha : (Subgroup.centralizer (A : Set Γ) : Set Γ).Infinite) :
    {g : Γ | g ∈ A ∧ IsOfFinOrder g}.encard ≤ {g : Γ | ‖g‖ ≤ 24 * δ}.encard := by
  let B := {g : Γ | ‖g‖ ≤ 24 * δ}
  have hb : B.Finite := hf _
  rw [← show B = {g : Γ | ‖g‖ ≤ 24 * δ} from rfl, ← hb.cast_ncard_eq]
  refine encard_le_of_collisions fun f hF => ?_
  choose n hn he using fun i => isOfFinOrder_iff_pow_eq_one.mp (hF i).2
  obtain ⟨R, hR⟩ := (Set.finite_range fun i => (n i : ℝ) * ‖f i‖).bddAbove
  have hr : ∀ i, (n i : ℝ) * ‖f i‖ ≤ R := fun i => hR (mem_range_self i)
  have hδ := h.nonneg
  have hR₀ : 0 ≤ R := le_trans (by positivity) (hr 0)
  obtain ⟨q, m, z, hq, hm, hz, hmp, hzq, hgap⟩ := central_segment (δ := δ) hch hf ha hR₀
  have hbound (i : Fin (B.ncard + 1)) : dist m (f i • m) ≤ 24 * δ := by
    have hpow : ∀ j ≤ n i, ‖f i ^ j‖ ≤ R := fun j hj =>
      norm_pow_le_mul_norm.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
        (norm_nonneg' (f i))).trans (hr i))
    refine h.dist_smul_le_of_minimal_pow (f i) (hn i) (ε := R) ?_ ?_ ?_ ?_ hm hz hmp hzq hgap
    · intro j hj; simpa [smul_eq_mul] using hpow j hj
    · intro j hj; rw [hq _ (A.pow_mem (hF i).1 _)]; exact hpow j hj
    · rw [he i, one_smul]
    · rw [he i, one_smul]
  let e : Fin (B.ncard + 1) → B := fun i => ⟨m⁻¹ * f i * m, by
    have ht := hbound i
    rw [smul_eq_mul, dist_eq_norm_inv_mul, ← mul_assoc] at ht
    exact ht⟩
  have : Finite B := hb.to_subtype
  obtain ⟨i, j, hij, heq⟩ := collision (show Nat.card B = B.ncard by
    rw [Nat.card_coe_set_eq]) e
  exact ⟨i, j, hij.ne, by simpa [e] using congrArg Subtype.val heq⟩

/-- Linear growth bound for a subgroup with infinite centralizer. -/
private theorem linear_bound_of_infinite_centralizer (h : IsDeltaHyperbolic Γ δ)
    (hch : HasUnitChains Γ) (hf : ∀ R : ℝ, {g : Γ | ‖g‖ ≤ R}.Finite)
    {A : Subgroup Γ} (ha : (Subgroup.centralizer (A : Set Γ) : Set Γ).Infinite) (R : ℕ) :
    {g : Γ | g ∈ A ∧ ‖g‖ ≤ R}.encard ≤ ↑(2 * R + 1 : ℕ) * {g : Γ | ‖g‖ ≤ 6 * δ + 1}.encard := by
  have hδ := h.nonneg
  have hr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  obtain ⟨q, m, z, hq, hm, hz, hmp, hzq, hgap⟩ := central_segment (δ := δ) hch hf ha hr
  let B := {g : Γ | g ∈ A ∧ ‖g‖ ≤ R}
  let C := {g : Γ | ‖m⁻¹ * g * m‖ ≤ 6 * δ + 1}
  let s (g : Γ) := dist 1 (g • m) - dist 1 m + R
  let i (g : Γ) := ⌊s g⌋₊
  have hp (g : Γ) (hg : g ∈ B) : dist 1 (g • (1 : Γ)) ≤ R := by
    rw [smul_eq_mul, mul_one, dist_one_left]; exact hg.2
  have hpos : ∀ g ∈ B, 0 ≤ s g ∧ s g ≤ 2 * R := by
    intro g hg
    have hs := abs_le.mp (abs_dist_smul_sub_le g (hp g hg) m)
    unfold s; constructor <;> linarith
  have hnear (g : Γ) (hg : g ∈ B) : gromovProduct (g • m) 1 q ≤ 2 * δ := by
    have h₀ : gromovProduct m 1 q ≤ 0 := by rw [gromovProduct_eq, dist_comm m]; linarith
    simpa using near_smul h g (hp g hg) ((hq g hg.1).trans_le hg.2) h₀
      (by rw [dist_comm]; linarith) (by linarith)
  have hi : MapsTo i B (Iic (2 * R)) := by
    intro g hg
    have hu : s g ≤ ((2 * R : ℕ) : ℝ) := by push_cast; exact (hpos g hg).2
    exact Nat.floor_le_of_le hu
  have hC : C.encard ≤ {g : Γ | ‖g‖ ≤ 6 * δ + 1}.encard := by
    refine encard_le_encard_of_injOn (f := fun g => m⁻¹ * g * m) (fun _ hg => hg) ?_
    intro g _ k _ he; simpa using he
  have hc : (Iic (2 * R) : Set ℕ).encard = ↑(2 * R + 1 : ℕ) := by
    have hset : (Iic (2 * R) : Set ℕ) = (Finset.range (2 * R + 1) : Set ℕ) := by
      ext j; simp only [mem_Iic, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    rw [hset, encard_coe_eq_coe_finsetCard, Finset.card_range]
  rw [← hc]
  refine le_trans (encard_le_mul_of_fibres i hi ?_) (mul_le_mul' le_rfl hC)
  intro g hg k hk he
  have hb : |dist 1 (g • m) - dist 1 (k • m)| ≤ 1 := by
    have hg' := Nat.floor_le (hpos g hg).1
    have hk' := Nat.floor_le (hpos k hk).1
    have eg := Nat.lt_floor_add_one (s g)
    have ek := Nat.lt_floor_add_one (s k)
    unfold i at he
    rw [he] at hg' eg
    unfold s at hg' hk' eg ek
    rw [abs_le]; constructor <;> linarith
  have ht := dist_le_of_near h (hnear g hg) (hnear k hk)
  change ‖m⁻¹ * (g⁻¹ * k) * m‖ ≤ 6 * δ + 1
  rw [show m⁻¹ * (g⁻¹ * k) * m = (g • m)⁻¹ * (k • m) by simp [smul_eq_mul, mul_assoc],
    ← dist_eq_norm_inv_mul]
  linarith

/-- For a subgroup of a normed group with at most `(2 * R + 1) * B` elements of norm at most `R`
for every natural `R`, each infinite-order element generates a subgroup of finite index. -/
private theorem finiteIndex_of_linear_bound {A : Subgroup Γ} {B : ℕ}
    (hb : ∀ R : ℕ, {g : Γ | g ∈ A ∧ ‖g‖ ≤ R}.encard ≤ ↑((2 * R + 1) * B : ℕ))
    (a : A) (ha : ¬ IsOfFinOrder a) : (Subgroup.zpowers a).FiniteIndex := by
  classical
  let H := Subgroup.zpowers a
  let L := ⌈‖(a : Γ)‖⌉₊
  let m := (2 * (L + 1) + 1) * B + 1
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  by_contra! hn
  have : Infinite (A ⧸ H) := hn
  let t : Fin m → A ⧸ H := fun i => Infinite.natEmbedding (A ⧸ H) i.val
  have ht : Function.Injective t := (Infinite.natEmbedding _).injective.comp Fin.val_injective
  choose r hr using fun i => QuotientGroup.mk_surjective (t i)
  obtain ⟨D, hd⟩ := (Set.finite_range fun i => ‖(r i : Γ)‖).bddAbove
  let n := ⌈D⌉₊ + 1
  have hn' : 0 < n := Nat.succ_pos _
  let R := n * (L + 1)
  let f : Fin m × Fin n → A := fun u => r u.1 * a ^ u.2.val
  have hq (u : Fin m × Fin n) : (f u : A ⧸ H) = t u.1 :=
    (QuotientGroup.mk_mul_of_mem _ (H.pow_mem (Subgroup.mem_zpowers a) u.2.val)).trans (hr _)
  have hi : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ he
    have hij : i = i' := ht ((hq (i, j)).symm.trans
      ((congrArg (QuotientGroup.mk (s := H)) he).trans (hq (i', j'))))
    subst i'
    have he' : a ^ j.val = a ^ j'.val := mul_left_cancel (show r i * a ^ j.val =
      r i * a ^ j'.val from he)
    exact Prod.ext rfl (Fin.val_injective (injective_pow_iff_not_isOfFinOrder.mpr ha he'))
  let C := {g : Γ | g ∈ A ∧ ‖g‖ ≤ R}
  have hb' : C.Finite ∧ C.ncard ≤ (2 * R + 1) * B := encard_le_coe_iff_finite_ncard_le.mp (hb R)
  have : Finite C := hb'.1.to_subtype
  have hm (u : Fin m × Fin n) : (f u : Γ) ∈ C := by
    refine ⟨(f u).2, ?_⟩
    have hD : ‖(r u.1 : Γ)‖ ≤ (n : ℝ) := by
      refine (hd (mem_range_self _)).trans ((Nat.le_ceil _).trans ?_)
      exact Nat.cast_le.mpr (Nat.le_succ _)
    have hL : ‖(a : Γ)‖ ≤ L := Nat.le_ceil _
    have hj : (u.2.val : ℝ) ≤ n := Nat.cast_le.mpr u.2.isLt.le
    change ‖(r u.1 : Γ) * ((a ^ u.2.val : A) : Γ)‖ ≤ (R : ℝ)
    rw [Subgroup.coe_pow]
    refine (norm_mul_le' _ _).trans ((add_le_add hD
      (norm_pow_le_mul_norm.trans (mul_le_mul hj hL
        (norm_nonneg' _) (Nat.cast_nonneg _)))).trans ?_)
    unfold R; push_cast; exact le_of_eq (by ring)
  let F : Fin m × Fin n → C := fun u => ⟨f u, hm u⟩
  have hF : Function.Injective F := fun _ _ he =>
    hi (Subtype.ext (congrArg (fun c : C => (c : Γ)) he))
  have ht' := Nat.card_le_card_of_injective F hF
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_coe_set_eq] at ht'
  have hh : (2 * R + 1) * B ≤ ((2 * (L + 1) + 1) * B) * n := by
    calc
      _ ≤ (2 * R + n) * B := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by unfold R; ring
  exact Nat.not_succ_le_self _ (Nat.le_of_mul_le_mul_right (ht'.trans (hb'.2.trans hh)) hn')

end Geometry

section CentralIndex

open Subgroup
open scoped IsMulCommutative commutatorElement

variable {G : Type*} [Group G]

/-- In a group with finitely many commutator values, the factorial of their number is a common
positive exponent taking all elements into the center. -/
private theorem commute_factorial [Finite (commutatorSet G)] (a b : G) :
    Commute (a ^ (Nat.card (commutatorSet G)).factorial) b := by
  let N := Nat.card (commutatorSet G)
  let F : Fin (N + 1) → commutatorSet G := fun i => ⟨⁅a ^ i.val, b⁆, _, _, rfl⟩
  obtain ⟨i, j, hij, he⟩ := collision (N := N) rfl F
  have h : Commute ((a ^ i.val)⁻¹ * a ^ j.val) b := by
    apply commute_inv_mul_of_commutator_eq
    exact congrArg Subtype.val he
  have hpow : (a ^ i.val)⁻¹ * a ^ j.val = a ^ (j.val - i.val) := by
    rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le (by omega)]
  rw [hpow] at h
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (m := j.val - i.val) (n := N) (by omega) (by omega)
  change Commute (a ^ N.factorial) b
  rw [hm, pow_mul]
  exact h.pow_left m

private theorem transfer_eq_power (H : Subgroup G) [H.FiniteIndex] [IsCyclic H]
    (hc : H ≤ center G) (x : G) :
    ((MonoidHom.transfer (MonoidHom.id H) x : H) : G) = x ^ H.index := by
  have key : ∀ (k : ℕ) (g : G), g⁻¹ * x ^ k * g ∈ H → g⁻¹ * x ^ k * g = x ^ k := by
    intro k g hg
    calc
      _ = g * (g⁻¹ * x ^ k * g) * g⁻¹ := by rw [mem_center_iff.mp (hc hg) g]; group
      _ = _ := by group
  rw [MonoidHom.transfer_eq_pow (MonoidHom.id H) x key]
  rfl

private theorem center_pow_factorial {B : ℕ} (ht : {x : G | IsOfFinOrder x}.encard ≤ B)
    (p : G →* G) (hp : ∀ x, p x = 1 → IsOfFinOrder x)
    (hc : ∀ x y, Commute (p x) (p y)) (x : G) : x ^ B.factorial ∈ center G := by
  have hsub : commutatorSet G ⊆ {x : G | IsOfFinOrder x} := by
    rintro _ ⟨a, b, rfl⟩
    exact hp _ (by rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]; exact hc _ _)
  obtain ⟨hf, hcard⟩ := encard_le_coe_iff_finite_ncard_le.mp ((encard_mono hsub).trans ht)
  have : Finite (commutatorSet G) := hf.to_subtype
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hcard
  rw [hm, pow_mul, mem_center_iff]
  intro y
  exact ((commute_factorial x y).pow_left m).symm.eq

/-- If a central cyclic subgroup has finite index and at most `B` elements have finite order, the
centre has index at most `B * B!`. -/
private theorem center_index_bound_of_cyclic (H : Subgroup G) [H.FiniteIndex] [IsCyclic H]
    (hc : H ≤ center G) {B : ℕ} (ht : {x : G | IsOfFinOrder x}.encard ≤ B) :
    (Set.univ : Set (G ⧸ center G)).encard ≤ ↑(B * B.factorial) := by
  let f := MonoidHom.transfer (MonoidHom.id H)
  let p : G →* G := H.subtype.comp f
  have hp : ∀ x, p x = 1 → IsOfFinOrder x := by
    intro x hx
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨H.index, Subgroup.index_pos, (transfer_eq_power H hc x).symm.trans hx⟩
  have hcomm : ∀ x y, Commute (p x) (p y) := fun x y =>
    (Subgroup.mem_center_iff.mp (hc (f y).property)) (p x)
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := f.range)
  obtain ⟨g, hg⟩ := z.property
  have hg' : g ^ B.factorial ∈ center G := center_pow_factorial ht p hp hcomm g
  let F := fun u : G × ℕ => ((u.1 * g ^ u.2 : G) : G ⧸ center G)
  have hs : (Set.univ : Set (G ⧸ center G)) ⊆
      F '' ({x : G | IsOfFinOrder x} ×ˢ (Finset.range B.factorial : Set ℕ)) := by
    intro y _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp (hz (f.rangeRestrict x))
    have hfg : f g ^ n = f x := by
      rw [hg]; exact congrArg (fun u : f.range => (u : H)) hn
    let t := x * (g ^ n)⁻¹
    have hft : f t = 1 := by unfold t; rw [map_mul, map_inv, map_zpow, hfg, mul_inv_cancel]
    have htt : IsOfFinOrder t := hp _ (by change H.subtype (f t) = 1; rw [hft, map_one])
    let k : ℤ := B.factorial
    have hk : 0 < k := by unfold k; exact_mod_cast Nat.factorial_pos B
    have hpos := Int.emod_nonneg n hk.ne'
    have hlt := Int.emod_lt_of_pos n hk
    let r := (n % k).toNat
    have hr : r < B.factorial := by unfold r; unfold k at *; omega
    have hnr : (r : ℤ) + k * (n / k) = n := by
      rw [show (r : ℤ) = n % k from Int.toNat_of_nonneg hpos, Int.emod_add_mul_ediv]
    have hde : t * g ^ r * (g ^ B.factorial) ^ (n / k) = x := by
      rw [mul_assoc t, ← zpow_natCast g r, ← zpow_natCast g B.factorial,
        ← zpow_mul, ← zpow_add, hnr]
      unfold t; group
    refine ⟨(t, r), ⟨htt, Finset.mem_range.mpr hr⟩, ?_⟩
    change (↑(t * g ^ r) : G ⧸ center G) = ↑x
    rw [← QuotientGroup.mk_mul_of_mem _ ((center G).zpow_mem hg' (n / k)), hde]
  refine (encard_mono hs).trans ((encard_image_le _ _).trans ?_)
  rw [encard_prod, encard_coe_eq_coe_finsetCard, Finset.card_range, Nat.cast_mul]
  exact mul_le_mul' ht le_rfl

end CentralIndex

/-! ### Uniform bounds on centralizers and commuting patterns -/

section Centralizers

variable {X Γ : Type*} [PseudoMetricSpace X] [NormedGroup Γ] {δ R : ℝ}

private theorem near_midpoint (h : IsDeltaHyperbolic X δ) {x y m z : X}
    (hm : dist x m ≤ dist x y / 2 + 1) (hm' : dist m y ≤ dist x y / 2 + 1)
    (hx : dist x z ≤ R) (hy : dist y z ≤ R) : dist m z ≤ R - dist x y / 2 + 1 + 2 * δ := by
  have h₀ := h.four_point x m y z
  rw [gromovProduct_eq, gromovProduct_eq, gromovProduct_eq] at h₀
  rcases min_cases ((dist x m + dist x y - dist m y) / 2)
    ((dist x y + dist x z - dist y z) / 2) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at h₀ <;> linarith

private theorem approximate_midpoint (hch : HasUnitChains X) (x y : X) :
    ∃ m, dist x m ≤ dist x y / 2 + 1 ∧ dist m y ≤ dist x y / 2 + 1 := by
  obtain ⟨n, c, h₀, hₙ, hc⟩ := hch x y
  refine ⟨c (n / 2), ?_⟩
  have hn := Nat.div_le_self n 2
  rw [← h₀, ← hₙ, hc 0 (Nat.zero_le n) _ hn, hc _ hn _ le_rfl, hc _ (Nat.zero_le _) _ le_rfl,
    Nat.cast_zero, zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hn))]
  have ha : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
  have hb : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
  constructor <;> linarith

/-- In a `δ`-hyperbolic normed group with unit chains, each finite subgroup has cardinality at
most that of the closed ball of radius `2 + 4δ` about the identity. -/
private theorem finite_subgroup_bound (h : IsDeltaHyperbolic Γ δ) (hch : HasUnitChains Γ)
    (A : Subgroup Γ) (ha : (A : Set Γ).Finite) :
    (A : Set Γ).encard ≤ {g : Γ | ‖g‖ ≤ 2 + 4 * δ}.encard := by
  classical
  obtain ⟨x, hx, hm⟩ := ha.exists_maximalFor (fun a => ‖a‖) _ ⟨1, A.one_mem⟩
  have hmax : ∀ y ∈ A, ‖y‖ ≤ ‖x‖ := fun y hy => le_of_not_gt fun ht => ht.not_ge (hm hy ht.le)
  obtain ⟨m, hm₁, hm₂⟩ := approximate_midpoint hch 1 x
  have hb (y : Γ) (hy : y ∈ A) : dist m y ≤ ‖x‖ / 2 + 1 + 2 * δ := by
    have h₁ : dist 1 y ≤ ‖x‖ := by rw [dist_one_left]; exact hmax y hy
    have h₂ : dist x y ≤ ‖x‖ := by
      rw [dist_eq_norm_inv_mul]; exact hmax _ (A.mul_mem (A.inv_mem hx) hy)
    have ht := near_midpoint h hm₁ hm₂ h₁ h₂
    rw [dist_one_left] at ht
    linarith
  refine encard_le_encard_of_injOn (f := fun g => m⁻¹ * g * m) ?_ ?_
  · intro g hg
    have h₀ (y : Γ) (hy : y ∈ A) : dist y (g • m) ≤ ‖x‖ / 2 + 1 + 2 * δ := by
      rw [← dist_smul g⁻¹, inv_smul_smul, dist_comm]
      exact hb _ (A.mul_mem (A.inv_mem hg) hy)
    have ht := near_midpoint h hm₁ hm₂ (h₀ 1 A.one_mem) (h₀ x hx)
    rw [dist_one_left, smul_eq_mul, dist_eq_norm_inv_mul, ← mul_assoc] at ht
    change ‖m⁻¹ * g * m‖ ≤ _
    linarith
  · intro a _ b _ he; simpa using he

/-- Uniform torsion and growth conditions for centralizers. -/
private structure CentralBounds (G : Type*) [Group G] (B : ℕ) : Prop where
  /-- A finite subgroup has at most `B` elements. -/
  small : ∀ A : Subgroup G, (A : Set G).Finite → (A : Set G).encard ≤ B
  /-- Torsion in any subgroup with infinite centralizer has at most `B` elements. -/
  torsion : ∀ A : Subgroup G, (Subgroup.centralizer (A : Set G) : Set G).Infinite →
    {g : G | g ∈ A ∧ IsOfFinOrder g}.encard ≤ B
  /-- Every infinite-order element of a subgroup with infinite centralizer generates a
  finite-index subgroup of it. -/
  index : ∀ A : Subgroup G, (Subgroup.centralizer (A : Set G) : Set G).Infinite →
    ∀ a : A, ¬ IsOfFinOrder a → (Subgroup.zpowers a).FiniteIndex

/-- A hyperbolic group admits uniform centralizer bounds. -/
private theorem exists_centralBounds {G ι : Type*} [Group G] [Finite ι] {P : Group.Generators G ι}
    (h : @IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ) : ∃ B, CentralBounds G B := by
  let _ := P.normedGroup
  have hf : ∀ R : ℝ, {g : G | ‖g‖ ≤ R}.Finite := by
    intro R
    have hball : {g : G | P.wordLength g ≤ ⌊R⌋₊}.Finite :=
      Set.finite_coe_iff.mp (P.finite_wordLength_le _)
    exact hball.subset fun _ hg => Nat.le_floor hg
  have h₁ := hf (2 + 4 * δ)
  have h₂ := hf (24 * δ)
  refine ⟨max {g : G | ‖g‖ ≤ 2 + 4 * δ}.ncard {g : G | ‖g‖ ≤ 24 * δ}.ncard, ?_, ?_, ?_⟩
  · intro A ha
    refine (finite_subgroup_bound h (hasUnitChains P) A ha).trans ?_
    rw [← h₁.cast_ncard_eq, Nat.cast_le]; exact le_max_left _ _
  · intro A ha
    refine (finite_torsion_of_infinite_centralizer h (hasUnitChains P) hf ha).trans ?_
    rw [← h₂.cast_ncard_eq, Nat.cast_le]; exact le_max_right _ _
  · intro A ha a hne
    refine finiteIndex_of_linear_bound (B := {g : G | ‖g‖ ≤ 6 * δ + 1}.ncard) ?_ a hne
    intro R
    rw [Nat.cast_mul, (hf _).cast_ncard_eq]
    exact linear_bound_of_infinite_centralizer h (hasUnitChains P) hf ha R

end Centralizers

variable {G : Type*} [Group G] {B : ℕ}

private theorem lifted_torsion {L : Subgroup G} (a : L) :
    IsOfFinOrder a ↔ IsOfFinOrder (a : G) := by
  simp only [isOfFinOrder_iff_pow_eq_one, ← Subgroup.coe_pow]
  refine exists_congr fun _ => and_congr_right fun _ => ?_
  exact ⟨fun he => congrArg (fun x : L => (x : G)) he, fun he => Subtype.ext he⟩

/-- Under the centralizer bounds with constant `B`, any `B + 1` distinct elements generate an
infinite group. -/
private theorem CentralBounds.infinite_closure (h : CentralBounds G B) {x : Fin (B + 1) → G}
    (hi : Function.Injective x) : (Subgroup.closure (range x) : Set G).Infinite := by
  intro hf
  have ht := ((Set.le_encard_iff_exists_fin_injective _ (B + 1)).mpr
    ⟨x, fun i => Subgroup.subset_closure (mem_range_self i), hi⟩).trans (h.small _ hf)
  exact Nat.not_succ_le_self _ (ENat.natCast_le_natCast.mp ht)

private theorem CentralBounds.exists_infinite_order (h : CentralBounds G B) {A : Subgroup G}
    (ha : (A : Set G).Infinite) (hc : (Subgroup.centralizer (A : Set G) : Set G).Infinite) :
    ∃ a ∈ A, ¬ IsOfFinOrder a := by
  by_contra! hh
  exact ha ((finite_of_encard_le_coe (h.torsion _ hc)).subset fun x hx => ⟨hx, hh x hx⟩)

private theorem infinite_double_centralizer {a : G} (ha : ¬ IsOfFinOrder a) :
    (Subgroup.centralizer (Subgroup.centralizer {a} : Set G) : Set G).Infinite := by
  have hl : Subgroup.zpowers a ≤ Subgroup.centralizer (Subgroup.centralizer {a} : Set G) := by
    rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
    exact fun _ hg => (Subgroup.mem_centralizer_singleton_iff.mp hg).eq
  exact Set.Infinite.mono hl (infinite_coe_iff.mp (infinite_zpowers.mpr ha))

private theorem CentralBounds.cyclic_index (h : CentralBounds G B) {a : G}
    (ha : ¬ IsOfFinOrder a) :
    (Subgroup.zpowers (⟨a, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl a)⟩ :
      Subgroup.centralizer {a})).FiniteIndex :=
  h.index _ (infinite_double_centralizer ha) _ (fun ht => ha ((lifted_torsion _).mp ht))

/-- Bound the index of the centre of an infinite-order centralizer. -/
private theorem CentralBounds.central_index (h : CentralBounds G B) {a : G}
    (ha : ¬ IsOfFinOrder a) :
    (Set.univ : Set (Subgroup.centralizer {a} ⧸ Subgroup.center (Subgroup.centralizer {a}))).encard
      ≤ ↑(B * B.factorial) := by
  let C := Subgroup.centralizer ({a} : Set G)
  let z : C := ⟨a, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl a)⟩
  have : (Subgroup.zpowers z).FiniteIndex := h.cyclic_index ha
  refine center_index_bound_of_cyclic (Subgroup.zpowers z) ?_ ?_
  · rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]
    exact fun g => Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp g.2).eq
  · refine le_trans ?_ (h.torsion C (infinite_double_centralizer ha))
    exact encard_le_encard_of_injOn (f := C.subtype)
      (fun g hg => ⟨g.2, (lifted_torsion g).mp hg⟩) C.subtype_injective.injOn

/-- Commuting with the generators implies commuting with their closure. -/
private theorem centralizes_closure {I : Type*} {x : I → G} {g : G} (h : ∀ i, Commute g (x i)) :
    ∀ a ∈ Subgroup.closure (range x), Commute g a := by
  have h₀ : g ∈ Subgroup.centralizer (Subgroup.closure (range x) : Set G) := by
    rw [Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff]
    rintro _ ⟨i, rfl⟩
    exact (h i).symm.eq
  exact fun a ha => (Subgroup.mem_centralizer_iff.mp h₀ _ ha).symm

/-- Two commuting sets with more elements than any finite subgroup give an infinite-order
`w` such that every element centralizing either set centralizes `w`, under the uniform bounds. -/
private theorem CentralBounds.common_element (h : CentralBounds G B) {x y : Fin (B + 1) → G}
    (hx : Function.Injective x) (hy : Function.Injective y) (hc : ∀ i j, Commute (x i) (y j)) :
    ∃ w : G, ¬ IsOfFinOrder w ∧ ∀ g : G,
      (∀ i, Commute g (x i)) ∨ (∀ j, Commute g (y j)) → Commute g w := by
  let X := Subgroup.closure (range x)
  let Y := Subgroup.closure (range y)
  have hxy : ∀ a ∈ X, ∀ b ∈ Y, Commute a b := by
    intro a ha
    refine centralizes_closure fun j => ?_
    exact (centralizes_closure (x := x) (fun i => (hc i j).symm) a ha).symm
  have hx' : (X : Set G).Infinite := h.infinite_closure hx
  have hy' : (Y : Set G).Infinite := h.infinite_closure hy
  obtain ⟨a, ha, hna⟩ := h.exists_infinite_order hx' (hy'.mono (by
    intro b hb; rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    exact fun c hc => (hxy c hc b hb).eq))
  obtain ⟨b, hb, hnb⟩ := h.exists_infinite_order hy' (hx'.mono (by
    intro c hc; rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    exact fun d hd => (hxy c hc d hd).symm.eq))
  let C := Subgroup.centralizer ({a} : Set G)
  let u : C := ⟨a, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl a)⟩
  let v : C := ⟨b, Subgroup.mem_centralizer_singleton_iff.mpr (hxy a ha b hb).symm⟩
  have : (Subgroup.zpowers u).FiniteIndex := h.cyclic_index hna
  obtain ⟨n, hn, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero (H := Subgroup.zpowers u)) v
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm
  have heq : a ^ k = b ^ n := congrArg (fun z : C => (z : G)) hk
  refine ⟨b ^ n, fun ht => hnb (ht.of_pow hn.ne'), fun g hg => ?_⟩
  rcases hg with hxg | hyg
  · rw [← heq]; exact (centralizes_closure hxg a ha).zpow_right k
  · exact (centralizes_closure hyg b hb).pow_right n

/-- A triangular commutation pattern has commutation strictly above its diagonal but nowhere
on its diagonal. There is no condition on the other entries. -/
private def Triangle {n : ℕ} (x y : Fin n → G) : Prop :=
  (∀ i j, i < j → Commute (x i) (y j)) ∧ (∀ i, ¬ Commute (x i) (y i))

private theorem Triangle.injective {n : ℕ} {x y : Fin n → G} (h : Triangle x y) :
    Function.Injective x ∧ Function.Injective y := by
  constructor
  · intro i j he
    rcases lt_trichotomy i j with hl | hl | hl
    · exact (h.2 j (he ▸ h.1 i j hl)).elim
    · exact hl
    · exact (h.2 i (he.symm ▸ h.1 j i hl)).elim
  · intro i j he
    rcases lt_trichotomy i j with hl | hl | hl
    · exact (h.2 i (he.symm ▸ h.1 i j hl)).elim
    · exact hl
    · exact (h.2 j (he ▸ h.1 j i hl)).elim

private theorem Triangle.center_bound {n : ℕ} {x y : Fin n → G} (h : Triangle x y) :
    (n : ℕ∞) ≤ (Set.univ : Set (G ⧸ Subgroup.center G)).encard := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  have key : ∀ i j, i < j → q (x i) ≠ q (x j) := by
    intro i j hij he
    have ht := (Subgroup.mem_center_iff.mp (QuotientGroup.eq.mp he)) (y j)
    have hc : Commute ((x i)⁻¹ * x j) (y j) := ht.symm
    have hm := (h.1 i j hij).mul_left hc
    rw [mul_inv_cancel_left] at hm
    exact h.2 j hm
  refine (Set.le_encard_iff_exists_fin_injective _ _).mpr
    ⟨fun i => q (x i), fun _ => Set.mem_univ _, ?_⟩
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => key j i h he.symm)
    (le_of_not_gt fun h => key i j h he)

/-- The centralizer bounds rule out large triangular patterns of commutation. -/
private theorem CentralBounds.no_triangle (h : CentralBounds G B)
    (x y : Fin ((B + 1) + (B * B.factorial + 1) + (B + 1)) → G) : ¬ Triangle x y := by
  intro ht
  let k := B * B.factorial + 1
  let n := B + 1 + k + (B + 1)
  let p : Fin (B + 1) → Fin n := fun i => ⟨i, by unfold n; omega⟩
  let m : Fin k → Fin n := fun i => ⟨B + 1 + i.val, by unfold n; omega⟩
  let s : Fin (B + 1) → Fin n := fun i => ⟨B + 1 + k + i.val, by unfold n; omega⟩
  have hpm : ∀ i j, p i < m j := fun i j => by change i.val < B + 1 + j.val; omega
  have hms : ∀ i j, m i < s j := fun i j => by
    change B + 1 + i.val < B + 1 + k + j.val; omega
  have hp : Function.Injective p := fun i j he => Fin.ext (congrArg (Fin.val (n := n)) he)
  have hs : Function.Injective s := fun i j he =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  have hps : ∀ i j, p i < s j := fun i j => by change i.val < B + 1 + k + j.val; omega
  obtain ⟨w, hw, hc⟩ := h.common_element (ht.injective.1.comp hp) (ht.injective.2.comp hs)
    fun i j => ht.1 _ _ (hps i j)
  let D := Subgroup.centralizer ({w} : Set G)
  let a : Fin k → D := fun i => ⟨x (m i), Subgroup.mem_centralizer_singleton_iff.mpr
    (hc _ (Or.inr fun j => ht.1 _ _ (hms i j)))⟩
  let b : Fin k → D := fun j => ⟨y (m j), Subgroup.mem_centralizer_singleton_iff.mpr
    (hc _ (Or.inl fun i => (ht.1 _ _ (hpm i j)).symm))⟩
  have hm : StrictMono m := fun i j hij => Nat.add_lt_add_left hij _
  have hh : Triangle a b := by
    refine ⟨fun i j hij => Subtype.ext (ht.1 _ _ (hm hij)).eq, fun i hh => ?_⟩
    exact ht.2 (m i) (congrArg (fun g : D => (g : G)) hh.eq)
  exact Nat.not_succ_le_self _ (ENat.natCast_le_natCast.mp
    (hh.center_bound.trans (h.central_index hw)))

/-! ### Finite tests in ultrapowers -/

open Filter

variable {n : ℕ}

/-- If a family of commutation tests admits no finite equivalent subfamily, triangular patterns
of every finite length exist. -/
private theorem triangle_of_no_test {I : Type*} (a : I → G)
    (h : ¬ ∃ D : Finset I, ∀ g : G, (∀ i ∈ D, Commute (a i) g) → ∀ i, Commute (a i) g) :
    ∃ x y : Fin n → G, Triangle x y := by
  classical
  push Not at h
  choose y hy i hi using h
  let D (j : ℕ) : Finset I := Nat.rec ∅ (fun _ d => insert (i d) d) j
  have hm : ∀ j k, j < k → i (D j) ∈ D k := by
    intro j k hjk
    induction k with
    | zero => omega
    | succ k ih =>
      change i (D j) ∈ insert (i (D k)) (D k)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hk | rfl
      · exact Finset.mem_insert_of_mem (ih hk)
      · exact Finset.mem_insert_self _ _
  exact ⟨fun j => a (i (D j.val)), fun j => y (D j.val), fun j k hjk =>
    hy _ _ (hm _ _ hjk), fun j => hi _⟩

private theorem triangle_in_base {ω : Ultrafilter ℕ} {x y : Fin n → Germ (ω : Filter ℕ) G}
    (h : Triangle x y) : ∃ a b : Fin n → G, Triangle a b := by
  choose a ha using fun i => show ∃ a : ℕ → G, Germ.ofFun a = x i from
    Germ.inductionOn (x i) fun a => ⟨a, rfl⟩
  choose b hb using fun i => show ∃ b : ℕ → G, Germ.ofFun b = y i from
    Germ.inductionOn (y i) fun b => ⟨b, rfl⟩
  have he (i j : Fin n) : Commute (x i) (y j) ↔ ∀ᶠ k in ω, Commute (a i k) (b j k) := by
    rw [← ha, ← hb]
    exact Germ.coe_eq (f := fun k => a i k * b j k) (g := fun k => b j k * a i k)
  have hc : ∀ᶠ k in ω, ∀ i j, i < j → Commute (a i k) (b j k) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · exact ((he i j).mp (h.1 i j hij)).mono fun _ hk _ => hk
    · exact Eventually.of_forall fun _ ht => False.elim (hij ht)
  have hn : ∀ᶠ k in ω, ∀ i, ¬ Commute (a i k) (b i k) := eventually_all.mpr fun i =>
    Ultrafilter.eventually_not.mpr fun hh => h.2 i ((he i i).mpr hh)
  obtain ⟨k, hk, hk'⟩ := (hc.and hn).exists
  exact ⟨fun i => a i k, fun i => b i k, hk, hk'⟩

/-- Let `G` be a group with a `δ`-hyperbolic word metric for a finite generating family `P`,
and let `ω` be any ultrafilter on `ℕ`. For any family `a` in the ultrapower of `G` along `ω`,
there is a finite set of indices `D` such that every element of the ultrapower commuting with
`a i` for all `i ∈ D` commutes with every `a i`. -/
public theorem finite_centralizer_test {ι I : Type*} [Finite ι] {P : Group.Generators G ι} {δ : ℝ}
    (hP : @IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ)
    {ω : Ultrafilter ℕ} (a : I → Germ (ω : Filter ℕ) G) :
    ∃ D : Finset I, ∀ g, (∀ i ∈ D, Commute (a i) g) → ∀ i, Commute (a i) g := by
  obtain ⟨B, hb⟩ := exists_centralBounds hP
  by_contra hn
  obtain ⟨_, _, ht⟩ := triangle_of_no_test (n := B + 1 + (B * B.factorial + 1) + (B + 1)) a hn
  obtain ⟨a, b, h⟩ := triangle_in_base ht
  exact hb.no_triangle a b h

/-- Let `G` be a group with a `δ`-hyperbolic word metric for a finite generating family `P`,
and let `ω` be any ultrafilter on `ℕ`. Let `a, b` be families with the same index type in the
ultrapower of `G` along `ω`. Suppose one element `c` of this ultrapower satisfies
`c * a i * c⁻¹ = b i` for every `i`. Then there is a finite set of indices `D` such that every
`g` satisfying `g * a i * g⁻¹ = b i` for all `i ∈ D` satisfies it for all `i`. -/
public theorem finite_conjugator_test {ι I : Type*} [Finite ι] {P : Group.Generators G ι} {δ : ℝ}
    (hP : @IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ)
    {ω : Ultrafilter ℕ} (a b : I → Germ (ω : Filter ℕ) G)
    {c : Germ (ω : Filter ℕ) G} (hc : ∀ i, c * a i * c⁻¹ = b i) :
    ∃ D : Finset I, ∀ g : Germ (ω : Filter ℕ) G,
      (∀ i ∈ D, g * a i * g⁻¹ = b i) → ∀ i, g * a i * g⁻¹ = b i := by
  obtain ⟨D, hD⟩ := finite_centralizer_test hP a
  have key (g : Germ (ω : Filter ℕ) G) (i : I) :
      Commute (a i) (c⁻¹ * g) ↔ g * a i * g⁻¹ = b i := by
    rw [← hc, commute_iff_eq]
    constructor
    · intro he
      calc
        _ = c * (c⁻¹ * g * a i) * g⁻¹ := by group
        _ = _ := by rw [← he]; group
    · intro he
      calc
        _ = c⁻¹ * (c * a i * c⁻¹) * g := by group
        _ = _ := by rw [← he]; group
  exact ⟨D, fun g hg i => (key g i).mp (hD _ (fun j hj => (key g j).mpr (hg j hj)) i)⟩

end Group.Generators

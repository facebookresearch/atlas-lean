/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short cycles seen by random walk on infinite Ramanujan graphs

The probability of ending at a vertex on a bounded-length nontrivial cycle tends to zero
for simple random walk on an infinite connected regular Ramanujan graph.

The return-walk growth bound gives a positive superharmonic function at the tree adjacency
spectral radius. Its logarithm bounds the expected number of short-cycle visits along
nonbacktracking walks. The radial walk recurrence and a smoothing estimate transfer that
bound to simple random walk.


## Attribution
UnsolvedMath record UM-01200011 (`AMR-011-0011`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Probability.RamanujanGraphShortCycleDensityAMR11Problem0011Wanted

/-- The number of walks of length `n` from `o` to `y` in `G`. -/
noncomputable def walkCount {V : Type*} (G : SimpleGraph V) (o y : V) (n : ℕ) : ℕ :=
  Nat.card {w : G.Walk o y // w.length = n}

/-- `x` lies on a nontrivial cycle of length at most `L`: some closed walk at `x` of positive length
at most `L` never immediately backtracks (iterated removal of backtracks leaves an edge). -/
def OnShortNontrivialCycle {V : Type*} (G : SimpleGraph V) (L : ℕ) (x : V) : Prop :=
  ∃ w : G.Walk x x, 0 < w.length ∧ w.length ≤ L ∧
    ∀ i : ℕ, 0 < i → i < w.length → w.getVert (i - 1) ≠ w.getVert (i + 1)

/-- The equality `limsup_n (walkCount G o o n / dⁿ)^{1/n} = 2 √(d - 1) / d` at the root `o`, with
no hypothesis on `G`. When `G` is `d`-regular with `d ≥ 1`, `walkCount G o o n / dⁿ` is the return
probability `p_n(o, o)` of simple random walk from `o` and the left side is its spectral radius,
which sees only the component of `o`; for a `0`-regular `G` the terms with `n ≥ 1` are `0 / 0` and
there is no random walk. For `d ≥ 2` the right side is the spectral radius of the `d`-regular tree
(R. Lyons and Y. Peres, Probability on Trees and Networks, corrected and updated paperback edition,
version of 19 August 2026, https://rdlyons.pages.iu.edu/prbtree/book.pdf, Proposition 7.35 with
`b = d - 1`; the fact is not proved here), and for `d ≤ 1` it is `0`. `Filter.limsup` of a real
sequence that is not bounded above is `0`, so for `d = 1` the equality also holds whenever the
sequence is unbounded above (for `d ≥ 2` it then fails). On an
infinite connected `d`-regular graph with `d ≥ 2` the equality
says that `G` is Ramanujan of degree `d`. It is no test for finite graphs: on `K₄`, a Ramanujan
graph with `d = 3`, the left side is `1`. -/
def IsRamanujan {V : Type*} (G : SimpleGraph V) (d : ℕ) (o : V) : Prop :=
  Filter.limsup (fun n : ℕ => ((walkCount G o o n : ℝ) / (d : ℝ) ^ n) ^ ((1 : ℝ) / n))
      Filter.atTop = 2 * Real.sqrt ((d : ℝ) - 1) / d

/-- Abért's Question 11, answered: on an infinite connected `d`-regular Ramanujan graph, for every
`L ≥ 1` the probability that simple random walk from `o` is at time `n` on a nontrivial cycle of
length at most `L` tends to `0`. -/
def ramanujanShortCycleProbabilityTendsToZero : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (d : ℕ), Infinite V → G.Connected →
    (∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = d) →
    ∀ o : V, IsRamanujan G d o → ∀ L : ℕ, 1 ≤ L →
      Filter.Tendsto
        (fun n : ℕ => (Nat.card {p : (y : V) × G.Walk o y //
            p.2.length = n ∧ OnShortNontrivialCycle G L p.1} : ℝ) / (d : ℝ) ^ n)
        Filter.atTop (nhds 0)

open Filter Finset

private abbrev WalksEndingIn {V : Type*} (G : SimpleGraph V) (S : V → Prop)
    (x : V) (n : ℕ) := {p : (y : V) × G.Walk x y // p.2.length = n ∧ S p.1}

private def walksZero {V : Type*} (G : SimpleGraph V) (S : V → Prop) (x : V) :
    WalksEndingIn G S x 0 ≃ {_u : Unit // S x} where
  toFun
    | ⟨⟨_, .nil⟩, _, h⟩ => ⟨(), h⟩
    | ⟨⟨_, .cons _ _⟩, h, _⟩ => by simp at h
  invFun q := ⟨⟨x, .nil⟩, rfl, q.2⟩
  left_inv := by
    rintro ⟨⟨_, w⟩, hw, hs⟩
    cases w with
    | nil => rfl
    | cons _ _ => simp at hw
  right_inv := by rintro ⟨⟨⟩, _⟩; rfl

private def walksSucc {V : Type*} (G : SimpleGraph V) (S : V → Prop) (x : V) (n : ℕ) :
    WalksEndingIn G S x (n + 1) ≃ (y : G.neighborSet x) × WalksEndingIn G S y n where
  toFun
    | ⟨⟨_, .nil⟩, h, _⟩ => by simp at h
    | ⟨⟨_, .cons h w⟩, hw, hs⟩ => ⟨⟨_, h⟩, ⟨⟨_, w⟩, by simpa using hw, hs⟩⟩
  invFun := fun ⟨⟨_, h⟩, ⟨⟨_, w⟩, hw, hs⟩⟩ => ⟨⟨_, .cons h w⟩, by exact congrArg (· + 1) hw, hs⟩
  left_inv := by
    rintro ⟨⟨_, w⟩, hw, hs⟩
    cases w with
    | nil => simp at hw
    | cons _ _ => rfl
  right_inv := by rintro ⟨⟨_, _⟩, ⟨⟨_, _⟩, _, _⟩⟩; rfl

private lemma finite_walksEndingIn {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (S : V → Prop) (n : ℕ) (x : V) : Finite (WalksEndingIn G S x n) := by
  induction n generalizing x with
  | zero => exact Finite.of_injective _ (walksZero G S x).injective
  | succ n ih =>
    have (y : G.neighborSet x) : Finite (WalksEndingIn G S y n) := ih y
    exact Finite.of_injective _ (walksSucc G S x n).injective

open scoped Classical in
private noncomputable def flag {X : Type*} (S : X → Prop) (x : X) : ℝ :=
  if S x then 1 else 0

private lemma flag_nonneg {X : Type*} (S : X → Prop) (x : X) : 0 ≤ flag S x := by
  classical
  simp only [flag]
  split <;> norm_num

private lemma flag_le_one {X : Type*} (S : X → Prop) (x : X) : flag S x ≤ 1 := by
  classical
  simp only [flag]
  split <;> norm_num

private noncomputable def adjacency {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] :
    (V → ℝ) →ₗ[ℝ] V → ℝ where
  toFun f x := ∑ y : G.neighborSet x, f y
  map_add' f g := by ext x; exact Finset.sum_add_distrib
  map_smul' c f := by ext x; exact Finset.mul_sum _ _ _ |>.symm

private lemma adjacency_apply {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (f : V → ℝ) (x : V) : adjacency G f x = ∑ y : G.neighborSet x, f y := rfl

private lemma adjacency_mono {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    {f g : V → ℝ} (h : f ≤ g) : adjacency G f ≤ adjacency G g :=
  fun _ => Finset.sum_le_sum fun _ _ => h _

private lemma adjacency_nonneg {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    {f : V → ℝ} (hf : 0 ≤ f) : 0 ≤ adjacency G f :=
  fun _ => Finset.sum_nonneg fun _ _ => hf _

private lemma le_adjacency_of_adj {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {f : V → ℝ} (hf : 0 ≤ f) {x y : V} (h : G.Adj x y) :
    f y ≤ adjacency G f x :=
  Finset.single_le_sum (f := fun z : G.neighborSet x => f z) (fun _ _ => hf _) (mem_univ ⟨y, h⟩)

private lemma adjacency_pow_flag {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (S : V → Prop) (n : ℕ) (x : V) :
    ((adjacency G) ^ n) (flag S) x = (Nat.card (WalksEndingIn G S x n) : ℝ) := by
  classical
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_apply_eq_self, Nat.card_congr (walksZero G S x)]
    by_cases h : S x
    · have e : {_u : Unit // S x} ≃ Unit :=
        ⟨Subtype.val, fun u => ⟨u, h⟩, fun _ => rfl, fun _ => rfl⟩
      rw [Nat.card_congr e]
      simp [flag, h]
    · have : IsEmpty {_u : Unit // S x} := ⟨fun p => h p.2⟩
      simp [flag, h]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, adjacency_apply, Nat.card_congr (walksSucc G S x n)]
    let (y : G.neighborSet x) : Fintype (WalksEndingIn G S y n) :=
      @Fintype.ofFinite _ (finite_walksEndingIn G S n y)
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum, ih]

private lemma adjacency_pow_return {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (o : V) (n : ℕ) : ((adjacency G) ^ n) (flag (· = o)) o = walkCount G o o n := by
  rw [adjacency_pow_flag]
  congr 1
  apply Nat.card_congr
  refine ⟨?_, fun w => ⟨⟨o, w.1⟩, w.2, rfl⟩, ?_, ?_⟩
  · rintro ⟨⟨y, w⟩, h, hy⟩
    change y = o at hy
    subst y
    exact ⟨w, h⟩
  · rintro ⟨⟨y, w⟩, h, hy⟩
    change y = o at hy
    subst y
    rfl
  · rintro ⟨w, h⟩
    rfl

private noncomputable def walkAverage {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (d : ℕ) : (V → ℝ) →ₗ[ℝ] V → ℝ := (d : ℝ)⁻¹ • adjacency G

private lemma walkAverage_pow_flag {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (d : ℕ) (S : V → Prop) (n : ℕ) (x : V) :
    ((walkAverage G d) ^ n) (flag S) x = (Nat.card (WalksEndingIn G S x n) : ℝ) / (d : ℝ) ^ n := by
  rw [walkAverage, smul_pow, inv_pow, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, adjacency_pow_flag, div_eq_inv_mul]

private lemma adjacency_pow_nonneg {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (n : ℕ) {f : V → ℝ} (hf : 0 ≤ f) : 0 ≤ (adjacency G ^ n) f := by
  induction n with
  | zero => simpa using hf
  | succ n ih => simpa only [pow_succ', mul_apply_eq_comp] using adjacency_nonneg G ih

private lemma adjacency_pow_le {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    {d : ℕ} (hdeg : ∀ x, Fintype.card (G.neighborSet x) = d)
    (n : ℕ) {f : V → ℝ} (hf : ∀ x, f x ≤ 1) (x : V) :
    (adjacency G ^ n) f x ≤ (d : ℝ) ^ n := by
  induction n generalizing x with
  | zero => simpa using hf x
  | succ n ih =>
    simp only [pow_succ', mul_apply_eq_comp, adjacency_apply]
    calc
      ∑ y : G.neighborSet x, (adjacency G ^ n) f y ≤
          ∑ _ : G.neighborSet x, (d : ℝ) ^ n := Finset.sum_le_sum fun _ _ => ih _
      _ = _ := by simp [hdeg]

section Superharmonic

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

private lemma summable_return {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ x, Fintype.card (G.neighborSet x) = d)
    {o : V} (hR : IsRamanujan G d o) {t : ℝ}
    (ht : 2 * Real.sqrt ((d : ℝ) - 1) < t)
    (ht₀ : 0 < t) :
    Summable fun n => (adjacency G ^ n) (flag (· = o)) o / t ^ n := by
  let u : ℕ → ℝ := fun n => (walkCount G o o n : ℝ) / (d : ℝ) ^ n
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hu₀ (n : ℕ) : 0 ≤ u n := by dsimp [u]; positivity
  have hu₁ (n : ℕ) : u n ≤ 1 := by
    change (walkCount G o o n : ℝ) / (d : ℝ) ^ n ≤ 1
    rw [div_le_iff₀ (pow_pos hd' _), one_mul, ← adjacency_pow_return]
    exact adjacency_pow_le G hdeg n (flag_le_one _) o
  let r : ℝ := (2 * Real.sqrt ((d : ℝ) - 1) + t) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrt : r < t := by dsimp [r]; linarith
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => u n ^ ((1 : ℝ) / n)) :=
    isBoundedUnder_of ⟨1, fun n => Real.rpow_le_one (hu₀ n) (hu₁ n) (by positivity)⟩
  have he : ∀ᶠ n : ℕ in atTop, u n ^ ((1 : ℝ) / n) < r / d := by
    apply eventually_lt_of_limsup_lt _ hb
    rw [hR]
    apply (div_lt_div_iff_of_pos_right hd').2
    dsimp [r]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  apply (summable_nat_add_iff (N + 1)).1
  refine ((summable_nat_add_iff (N + 1)).2
    (summable_geometric_of_lt_one (by positivity : 0 ≤ r / t)
      ((div_lt_one ht₀).2 hrt))).of_nonneg_of_le ?_ ?_
  · intro n
    exact div_nonneg (adjacency_pow_nonneg G _ (flag_nonneg _) o) (by positivity)
  · intro n
    let m := n + (N + 1)
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [m]; omega : m ≠ 0)
    have hh := hN m (by dsimp [m]; omega)
    have hrpow : ((r / d) ^ m : ℝ) ^ ((1 : ℝ) / m) = r / d := by
      rw [← Real.rpow_natCast_mul (by positivity)]
      rw [mul_one_div_cancel hm, Real.rpow_one]
    rw [← hrpow] at hh
    have hh' := (Real.rpow_lt_rpow_iff (hu₀ m) (by positivity) (by positivity)).1 hh
    change (adjacency G ^ m) (flag (· = o)) o / t ^ m ≤ (r / t) ^ m
    rw [adjacency_pow_return, div_pow, div_le_div_iff_of_pos_right (pow_pos ht₀ _)]
    apply le_of_lt
    rw [div_pow, lt_div_iff₀ (pow_pos hd' _)] at hh'
    dsimp [u] at hh'
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ hd'.ne')] at hh'

private lemma summable_of_summable_adj {o : V} {t : ℝ} (ht : 0 < t) {x y : V}
    (hxy : G.Adj x y) (h : Summable fun n => (adjacency G ^ n) (flag (· = o)) x / t ^ n) :
    Summable fun n => (adjacency G ^ n) (flag (· = o)) y / t ^ n := by
  refine (((summable_nat_add_iff 1).2 h).mul_left t).of_nonneg_of_le
    (fun n => div_nonneg (adjacency_pow_nonneg G n (flag_nonneg _) _) (by positivity)) ?_
  intro n
  calc
    _ ≤ (adjacency G ^ (n + 1)) (flag (· = o)) x / t ^ n := by
      rw [div_le_div_iff_of_pos_right (pow_pos ht n), pow_succ', mul_apply_eq_comp]
      exact le_adjacency_of_adj (adjacency_pow_nonneg G n (flag_nonneg _)) hxy
    _ = _ := by rw [pow_succ t]; field_simp

omit [G.LocallyFinite] in
private lemma propagate_backwards (Q : V → Prop)
    (step : ∀ ⦃x y : V⦄, G.Adj x y → Q y → Q x) {x y : V} (w : G.Walk x y) :
    Q y → Q x := by
  induction w with
  | nil => exact id
  | cons e _ ih => exact fun h => step e (ih h)

private lemma summable_at_vertex {o : V} {t : ℝ} (ht : 0 < t) (hconn : G.Connected)
    (h : Summable fun n => (adjacency G ^ n) (flag (· = o)) o / t ^ n) (x : V) :
    Summable fun n => (adjacency G ^ n) (flag (· = o)) x / t ^ n := by
  obtain ⟨w⟩ := hconn x o
  exact propagate_backwards _ (fun {_ _} e he => summable_of_summable_adj ht e.symm he) w h

open scoped Classical in
private lemma discountedWalks {o : V} {t : ℝ} (ht : 0 < t) (hconn : G.Connected)
    (ho : Summable fun n => (adjacency G ^ n) (flag (· = o)) o / t ^ n) :
    ∃ f : V → ℝ, f o = 1 ∧ (∀ x, 0 < f x) ∧ ∀ x, adjacency G f x ≤ t * f x := by
  let a := fun n x => (adjacency G ^ n) (flag (· = o)) x / t ^ n
  let g := fun x => ∑' n, a n x
  have ha (n x) : 0 ≤ a n x :=
    div_nonneg (adjacency_pow_nonneg G n (flag_nonneg _) _) (by positivity)
  have hg (x) : 0 ≤ g x := tsum_nonneg fun n => ha n x
  have hs (x) : Summable (fun n => a n x) := summable_at_vertex ht hconn ho x
  have hgo : 0 < g o := by
    have hh := (hs o).le_tsum 0 fun n _ => ha n o
    have : a 0 o = 1 := by simp [a, flag]
    linarith
  have hG (x) : adjacency G g x ≤ t * g x := by
    rw [adjacency_apply]
    change (∑ y : G.neighborSet x, ∑' n, a n y) ≤ t * g x
    rw [← Summable.tsum_finsetSum (s := Finset.univ)
      (f := fun (y : G.neighborSet x) n => a n y) (fun y _ => hs y)]
    have he (n) : (∑ y : G.neighborSet x, a n y) = t * a (n + 1) x := by
      simp only [a, pow_succ', mul_apply_eq_comp, adjacency_apply, pow_succ t,
        ← Finset.sum_div]
      field_simp
    simp_rw [he, tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ ht.le
    have h := (hs x).sum_add_tsum_nat_add 1
    change (∑' n, a (n + 1) x) ≤ ∑' n, a n x
    rw [← h, Finset.sum_range_one]
    exact le_add_of_nonneg_left (ha 0 x)
  let f := fun x => g x / g o
  have hfo : f o = 1 := div_self hgo.ne'
  have hf (x) : 0 ≤ f x := div_nonneg (hg x) hgo.le
  have hF (x) : adjacency G f x ≤ t * f x := by
    rw [adjacency_apply, ← Finset.sum_div, ← adjacency_apply, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hG x) hgo.le
  refine ⟨f, hfo, fun x => ?_, hF⟩
  obtain ⟨w⟩ := hconn x o
  apply propagate_backwards (fun x => 0 < f x) (fun {_ _} e ih => ?_) w (hfo ▸ zero_lt_one)
  have he := (le_adjacency_of_adj hf e).trans (hF _)
  exact pos_of_mul_pos_right (ih.trans_le he) ht.le

private lemma superharmonic_of_ramanujan {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ x, Fintype.card (G.neighborSet x) = d)
    (hconn : G.Connected) {o : V} (hR : IsRamanujan G d o) :
    ∃ f : V → ℝ, (∀ x, 0 < f x) ∧
      ∀ x, adjacency G f x ≤ (2 * Real.sqrt ((d : ℝ) - 1)) * f x := by
  let radius := 2 * Real.sqrt ((d : ℝ) - 1)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hrad : 0 < radius :=
    mul_pos (by norm_num) (Real.sqrt_pos.2 (by linarith))
  let t : ℕ → ℝ := fun k => radius + 1 / ((k : ℝ) + 1)
  have hlt (k : ℕ) : radius < t k := lt_add_of_pos_right _ (by positivity)
  have hpos (k : ℕ) : 0 < t k := hrad.trans (hlt k)
  choose f hfo hf hF using fun k => discountedWalks (hpos k) hconn
    (summable_return (by omega : 0 < d) hdeg hR (hlt k) (hpos k))
  have ht₁ (k : ℕ) : t k ≤ radius + 1 := by
    change radius + 1 / ((k : ℝ) + 1) ≤ radius + 1
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact add_le_add_right ((div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).2 hk) radius
  have hstep (k : ℕ) {x y : V} (e : G.Adj x y) : f k y ≤ (radius + 1) * f k x :=
    ((le_adjacency_of_adj (fun z => (hf k z).le) e).trans (hF k x)).trans
      (mul_le_mul_of_nonneg_right (ht₁ k) (hf k x).le)
  have hbounds (x : V) : ∃ a b : ℝ, 0 < a ∧ ∀ k, a ≤ f k x ∧ f k x ≤ b := by
    obtain ⟨w⟩ := hconn x o
    refine propagate_backwards
      (fun x => ∃ a b : ℝ, 0 < a ∧ ∀ k, a ≤ f k x ∧ f k x ≤ b)
      (fun {_ _} e ih => ?_) w
      ⟨1, 1, by norm_num, fun k => by rw [hfo k]; exact ⟨le_rfl, le_rfl⟩⟩
    obtain ⟨a, b, ha, hab⟩ := ih
    refine ⟨a / (radius + 1), (radius + 1) * b, by positivity, fun k => ⟨?_, ?_⟩⟩
    · exact (div_le_iff₀ (by positivity)).2 (by rw [mul_comm]; exact (hab k).1.trans (hstep k e))
    · exact (hstep k e.symm).trans (mul_le_mul_of_nonneg_left (hab k).2 (by positivity))
  let F := fun x => Filter.liminf (fun k => f k x) atTop
  have hb (x : V) : IsBoundedUnder (· ≤ ·) atTop (fun k => f k x) := by
    obtain ⟨a, b, _, h⟩ := hbounds x
    exact isBoundedUnder_of ⟨b, fun k => (h k).2⟩
  have hl (x : V) : IsBoundedUnder (· ≥ ·) atTop (fun k => f k x) :=
    isBoundedUnder_of ⟨0, fun k => (hf k x).le⟩
  refine ⟨F, fun x => ?_, fun x => ?_⟩
  · obtain ⟨a, b, ha, hab⟩ := hbounds x
    exact ha.trans_le (le_liminf_of_le (hb x).isCoboundedUnder_ge
      (Eventually.of_forall fun k => (hab k).1))
  · have ht : Tendsto t atTop (nhds radius) := by
      simpa [t] using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    by_contra! h
    obtain ⟨ε, hε, hhε⟩ : ∃ ε : ℝ, 0 < ε ∧
        radius * F x < adjacency G F x - (Fintype.card (G.neighborSet x) : ℝ) * ε := by
      rw [hdeg]
      let gap := adjacency G F x - radius * F x
      have hg : 0 < gap := sub_pos.2 h
      let ε := gap / ((d : ℝ) + 1)
      have hε : 0 < ε := by dsimp [ε]; positivity
      have he : ((d : ℝ) + 1) * ε = gap := by dsimp [ε]; field_simp
      refine ⟨ε, hε, ?_⟩
      dsimp [gap] at he
      linarith
    let a := adjacency G F x - (Fintype.card (G.neighborSet x) : ℝ) * ε
    have he (y : G.neighborSet x) : ∀ᶠ k in atTop, F y - ε < f k y :=
      eventually_lt_of_lt_liminf (sub_lt_self _ hε) (hl y)
    have hE : ∀ᶠ k in atTop, ∀ y : G.neighborSet x, F y - ε < f k y :=
      (Filter.eventually_all).2 he
    have hA : ∀ᶠ k in atTop, a / t k ≤ f k x := hE.mono fun k hk => by
      apply (div_le_iff₀ (hpos k)).2
      have H : a ≤ adjacency G (f k) x := by
        simpa [a, adjacency_apply, Finset.sum_sub_distrib] using
          (Finset.sum_le_sum fun (y : G.neighborSet x) (_ : y ∈ univ) => (hk y).le)
      exact H.trans (by simpa only [mul_comm] using hF k x)
    have hlim := tendsto_const_nhds.div ht hrad.ne' (a := a)
    have hc : F x < a / radius := (lt_div_iff₀ hrad).2 (by rw [mul_comm]; exact hhε)
    obtain ⟨c, hc₁, hc₂⟩ := exists_between hc
    have hC : ∀ᶠ k in atTop, c ≤ f k x :=
      ((hlim.eventually (eventually_gt_nhds hc₂)).and hA).mono fun _ hk => hk.1.le.trans hk.2
    exact (not_lt_of_ge (le_liminf_of_le (hb x).isCoboundedUnder_ge hC)) hc₁

end Superharmonic

section Nonbacktracking

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

private def dartOfNeighbor (x : V) (y : G.neighborSet x) : G.Dart := ⟨(x, y), y.2⟩

private def previousNeighbor (e : G.Dart) : G.neighborSet e.snd := ⟨e.fst, e.adj.symm⟩

open scoped Classical in
private noncomputable def forwardNeighbors (e : G.Dart) : Finset (G.neighborSet e.snd) :=
  univ.erase (previousNeighbor e)

private noncomputable def firstAverage (G : SimpleGraph V) [G.LocallyFinite]
    (d : ℕ) : (G.Dart → ℝ) →ₗ[ℝ] V → ℝ where
  toFun f x := (d : ℝ)⁻¹ * ∑ y : G.neighborSet x, f (dartOfNeighbor x y)
  map_add' f g := by ext x; simp [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by ext x; simp [Finset.mul_sum, mul_left_comm]

private noncomputable def forwardAverage (G : SimpleGraph V) [G.LocallyFinite]
    (b : ℕ) : (G.Dart → ℝ) →ₗ[ℝ] G.Dart → ℝ where
  toFun f e := (b : ℝ)⁻¹ * ∑ y ∈ forwardNeighbors e, f (dartOfNeighbor e.snd y)
  map_add' f g := by ext e; simp [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by ext e; simp [Finset.mul_sum, mul_left_comm]

private lemma forwardAverage_apply (b : ℕ) (f : G.Dart → ℝ) (e : G.Dart) :
    forwardAverage G b f e =
      (b : ℝ)⁻¹ * ∑ y ∈ forwardNeighbors e, f (dartOfNeighbor e.snd y) := rfl

private lemma firstAverage_apply (d : ℕ) (f : G.Dart → ℝ) (x : V) :
    firstAverage G d f x = (d : ℝ)⁻¹ * ∑ y : G.neighborSet x, f (dartOfNeighbor x y) := rfl

private lemma forwardNeighbors_card {b : ℕ} (hd : ∀ x, Fintype.card (G.neighborSet x) = b + 1)
    (e : G.Dart) : (forwardNeighbors e).card = b := by
  classical
  simp [forwardNeighbors, hd]

private lemma forwardAverage_mono (b : ℕ) {f g : G.Dart → ℝ} (h : f ≤ g) :
    forwardAverage G b f ≤ forwardAverage G b g :=
  fun _ => mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => h _) (by positivity)

private lemma firstAverage_mono (d : ℕ) {f g : G.Dart → ℝ} (h : f ≤ g) :
    firstAverage G d f ≤ firstAverage G d g :=
  fun _ => mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => h _) (by positivity)

private lemma forwardAverage_pow_mono (b n : ℕ) {f g : G.Dart → ℝ} (h : f ≤ g) :
    (forwardAverage G b ^ n) f ≤ (forwardAverage G b ^ n) g := by
  induction n with
  | zero => simpa using h
  | succ n ih => simpa only [pow_succ', mul_apply_eq_comp] using forwardAverage_mono b ih

private lemma forwardAverage_const {b : ℕ} (hb : 0 < b)
    (hd : ∀ x, Fintype.card (G.neighborSet x) = b + 1) (c : ℝ) :
    forwardAverage G b (fun _ => c) = fun _ => c := by
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  ext e
  rw [forwardAverage_apply, Finset.sum_const, forwardNeighbors_card hd, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hbr, one_mul]

private lemma firstAverage_const {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ x, Fintype.card (G.neighborSet x) = d) (c : ℝ) :
    firstAverage G d (fun _ => c) = fun _ => c := by
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  ext x
  rw [firstAverage_apply, Finset.sum_const, card_univ, hdeg, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hdr, one_mul]

private def headValues (f : V → ℝ) (e : G.Dart) : ℝ := f e.snd

private def tailValues (f : V → ℝ) (e : G.Dart) : ℝ := f e.fst

private lemma forwardAverage_tail {b : ℕ} (hb : 0 < b)
    (hd : ∀ x, Fintype.card (G.neighborSet x) = b + 1) (f : V → ℝ) :
    forwardAverage G b (tailValues f) = headValues f := by
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  ext e
  rw [forwardAverage_apply]
  change (b : ℝ)⁻¹ * (∑ _ ∈ forwardNeighbors e, f e.snd) = f e.snd
  rw [Finset.sum_const, forwardNeighbors_card hd, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hbr, one_mul]

private lemma firstAverage_tail {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ x, Fintype.card (G.neighborSet x) = d) (f : V → ℝ) :
    firstAverage G d (tailValues f) = f := by
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  ext x
  rw [firstAverage_apply]
  change (d : ℝ)⁻¹ * (∑ _ : G.neighborSet x, f x) = f x
  rw [Finset.sum_const, card_univ, hdeg, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hdr, one_mul]

private lemma forwardAverage_head {b : ℕ} (hb : 0 < b) (f : V → ℝ) (e : G.Dart) :
    (b : ℝ) * forwardAverage G b (headValues f) e + tailValues f e =
      adjacency G f e.snd := by
  classical
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [forwardAverage_apply, ← mul_assoc, mul_inv_cancel₀ hbr, one_mul]
  exact sum_erase_add _ _ (mem_univ (previousNeighbor e))

private noncomputable def dartExpectation (G : SimpleGraph V) [G.LocallyFinite]
    (b n : ℕ) (o : V) : (G.Dart → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj o).comp ((firstAverage G (b + 1)).comp (forwardAverage G b ^ n))

private lemma dartExpectation_apply (b n : ℕ) (o : V) (g : G.Dart → ℝ) :
    dartExpectation G b n o g = firstAverage G (b + 1) ((forwardAverage G b ^ n) g) o := rfl

private lemma dartExpectation_mono {b n : ℕ} {o : V} {f g : G.Dart → ℝ} (h : f ≤ g) :
    dartExpectation G b n o f ≤ dartExpectation G b n o g :=
  firstAverage_mono _ (forwardAverage_pow_mono b n h) o

private lemma dartExpectation_const {b : ℕ} (hb : 0 < b)
    (hd : ∀ x, Fintype.card (G.neighborSet x) = b + 1) (n : ℕ) (o : V) (c : ℝ) :
    dartExpectation G b n o (fun _ => c) = c := by
  have he (n : ℕ) : (forwardAverage G b ^ n) (fun _ => c) = fun _ => c := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, forwardAverage_const hb hd]
  rw [dartExpectation_apply, he, firstAverage_const (by omega) hd]

private noncomputable def nonbacktrackingAverage (G : SimpleGraph V) [G.LocallyFinite]
    (b : ℕ) (o : V) : ℕ → (V → ℝ) →ₗ[ℝ] ℝ
  | 0 => LinearMap.proj o
  | n + 1 => (dartExpectation G b n o).comp (LinearMap.funLeft ℝ ℝ fun e => e.snd)

private lemma dartExpectation_tail {b : ℕ} (hb : 0 < b)
    (hd : ∀ x, Fintype.card (G.neighborSet x) = b + 1) (f : V → ℝ) (o : V) (n : ℕ) :
    dartExpectation G b n o (tailValues f) = nonbacktrackingAverage G b o n f := by
  cases n with
  | zero =>
    simp [dartExpectation_apply, nonbacktrackingAverage,
      firstAverage_tail (by omega : 0 < b + 1) hd]
  | succ n =>
    rw [dartExpectation_apply, pow_succ, mul_apply_eq_comp, forwardAverage_tail hb hd]
    rfl

private lemma dartExpectation_forward {b n : ℕ} (o : V) (f : G.Dart → ℝ) :
    dartExpectation G b n o (forwardAverage G b f) = dartExpectation G b (n + 1) o f := by
  simp [dartExpectation_apply, pow_succ, mul_apply_eq_comp]

private lemma nonbacktracking_recurrence {b : ℕ} (hb : 0 < b)
    (hd : ∀ x, Fintype.card (G.neighborSet x) = b + 1) (f : V → ℝ) (o : V) (n : ℕ) :
    nonbacktrackingAverage G b o (n + 1) (adjacency G f) =
      (b : ℝ) * nonbacktrackingAverage G b o (n + 2) f +
        nonbacktrackingAverage G b o n f := by
  have he : headValues (adjacency G f) =
      (b : ℝ) • forwardAverage G b (headValues f) + tailValues f := by
    ext e
    exact (forwardAverage_head hb f e).symm
  change dartExpectation G b n o (headValues (adjacency G f)) =
    (b : ℝ) * dartExpectation G b (n + 1) o (headValues f) + _
  rw [he, map_add, map_smul, smul_eq_mul, dartExpectation_forward, dartExpectation_tail hb hd]

private lemma concave_seq_bound {a : ℕ → ℝ}
    (h : ∀ n, a (n + 2) + a n ≤ 2 * a (n + 1)) (m k : ℕ) :
    a (m + k) ≤ a m + (k : ℝ) * (a (m + 1) - a m) := by
  have hs : Antitone (fun n => a (n + 1) - a n) :=
    antitone_nat_of_succ_le (fun n => by linarith [h n])
  induction k with
  | zero => simp
  | succ k ih =>
    have he := hs (Nat.le_add_right m k)
    dsimp at he
    rw [Nat.cast_succ]
    change a (m + k + 1) ≤ a m + ((k : ℝ) + 1) * (a (m + 1) - a m)
    linarith

private lemma concave_seq_step {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : ∀ n, a (n + 2) + a n ≤ 2 * a (n + 1)) (n : ℕ) : a n ≤ a (n + 1) := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := exists_nat_gt (a n / (a n - a (n + 1)))
  have hk' := (div_lt_iff₀ (sub_pos.2 hlt)).1 hk
  linarith [concave_seq_bound h n k, ha (n + k)]

private lemma forward_scaled_concave {b : ℕ} (hb : 0 < b)
    (hd : ∀ x, Fintype.card (G.neighborSet x) = b + 1)
    {r : ℝ} (hr : 0 < r) (hsq : r ^ 2 = b)
    {f : V → ℝ} (hf : ∀ x, adjacency G f x ≤ 2 * r * f x) (e : G.Dart) :
    let a : ℕ → ℝ
     | 0 => f e.fst
     | n + 1 => r ^ (n + 1) * (forwardAverage G b ^ n) (headValues f) e
    ∀ n, a (n + 2) + a n ≤ 2 * a (n + 1) := by
  intro a n
  have hh : (b : ℝ) • forwardAverage G b (headValues f) + tailValues f ≤
      (2 * r) • headValues f := fun e' => by
    change (b : ℝ) * forwardAverage G b (headValues f) e' + tailValues f e' ≤ 2 * r * f e'.snd
    rw [forwardAverage_head hb f e']
    exact hf _
  have he := forwardAverage_pow_mono b n hh e
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← mul_apply_eq_comp, ← pow_succ] at he
  have ht : r ^ n * (forwardAverage G b ^ n) (tailValues f) e = a n := by
    cases n with
    | zero => simp [a, tailValues]
    | succ n => simp only [a, pow_succ (forwardAverage G b), mul_apply_eq_comp,
        forwardAverage_tail hb hd]
  rw [← ht]
  have H := mul_le_mul_of_nonneg_left he (pow_nonneg hr.le n)
  dsimp [a]
  rw [pow_add r n 2, pow_succ r n, hsq]
  linarith

private lemma edge_ratio_of_superharmonic {b : ℕ} (hb : 0 < b)
    (hd : ∀ x, Fintype.card (G.neighborSet x) = b + 1)
    {r : ℝ} (hr : 0 < r) (hsq : r ^ 2 = b) {f : V → ℝ}
    (hpos : ∀ x, 0 < f x) (hf : ∀ x, adjacency G f x ≤ 2 * r * f x) (e : G.Dart) :
    f e.fst ≤ r * f e.snd := by
  let a : ℕ → ℝ
    | 0 => f e.fst
    | n + 1 => r ^ (n + 1) * (forwardAverage G b ^ n) (headValues f) e
  have ha (n : ℕ) : 0 ≤ a n := by
    cases n with
    | zero => exact (hpos _).le
    | succ n =>
      have hn := forwardAverage_pow_mono b n (show 0 ≤ headValues f from fun _ => (hpos _).le) e
      apply mul_nonneg (pow_nonneg hr.le _)
      simpa only [map_zero, Pi.zero_apply] using hn
  simpa [a, headValues] using concave_seq_step ha (forward_scaled_concave hb hd hr hsq hf e) 0

end Nonbacktracking

section ShortCycles

variable {V : Type*} {G : SimpleGraph V}

private def NoBacktrack {x y : V} (w : G.Walk x y) : Prop :=
  ∀ i : ℕ, 0 < i → i < w.length → w.getVert (i - 1) ≠ w.getVert (i + 1)

private lemma closed_length_ge_three {x : V} {w : G.Walk x x}
    (hw : 0 < w.length) (hn : NoBacktrack w) : 3 ≤ w.length := by
  by_contra! hbad
  rcases (show w.length = 1 ∨ w.length = 2 by omega) with h | h
  · have e := w.adj_getVert_succ (i := 0) hw
    simp [← h] at e
  · have hne := hn 1 (by omega) (by omega)
    have h₂ : w.getVert 2 = x := h ▸ w.getVert_length
    exact hne (by simpa using h₂.symm)

private lemma noBacktrack_reverse {x y : V} {w : G.Walk x y} (hn : NoBacktrack w) :
    NoBacktrack w.reverse := by
  intro i hi hj
  rw [SimpleGraph.Walk.length_reverse] at hj
  simp only [SimpleGraph.Walk.getVert_reverse]
  convert (hn (w.length - i) (by omega) (by omega)).symm using 2; omega

private lemma trim_closed {x : V} {w : G.Walk x x} (hw : 0 < w.length) (hn : NoBacktrack w)
    (he : w.getVert 1 = w.getVert (w.length - 1)) :
    ∃ v : G.Walk (w.getVert 1) (w.getVert 1),
      v.length = w.length - 2 ∧ 0 < v.length ∧ NoBacktrack v := by
  have h3 := closed_length_ge_three hw hn
  let p := (w.drop 1).take (w.length - 2)
  have hp : (w.drop 1).getVert (w.length - 2) = w.getVert 1 := by
    rw [SimpleGraph.Walk.drop_getVert, show 1 + (w.length - 2) = w.length - 1 by omega]
    exact he.symm
  let v := p.copy rfl hp
  have hlen : v.length = w.length - 2 := by
    simp [v, p, min_eq_left (show w.length - 2 ≤ w.length - 1 by omega)]
  refine ⟨v, hlen, by omega, fun i hi hj => ?_⟩
  have hget (j : ℕ) (hj : j ≤ w.length - 2) : v.getVert j = w.getVert (1 + j) := by
    simp [v, p, min_eq_right hj]
  rw [hget _ (by omega), hget _ (by omega)]
  convert hn (i + 1) (by omega) (by omega) using 2 <;> omega

private lemma no_short_cycle_small_degree [G.LocallyFinite] [Infinite V]
    {d : ℕ} (hd : d ≤ 2) (hdeg : ∀ x, Fintype.card (G.neighborSet x) = d)
    (hconn : G.Connected) (L : ℕ) (x : V) : ¬ OnShortNontrivialCycle G L x := by
  classical
  rintro ⟨w, hw, _, hn⟩
  let P (n : ℕ) := ∃ (y : V) (v : G.Walk y y), v.length = n ∧ 0 < v.length ∧ NoBacktrack v
  have hex : ∃ n, P n := ⟨w.length, x, w, rfl, hw, hn⟩
  obtain ⟨y, v, hv, hpos, hnb⟩ := Nat.find_spec hex
  have hlen := closed_length_ge_three hpos hnb
  have hne : v.getVert 1 ≠ v.getVert (v.length - 1) := by
    intro he
    obtain ⟨u, hu, hu₀, huₙ⟩ := trim_closed hpos hnb he
    have hle := Nat.find_min' hex (show P u.length from ⟨_, u, rfl, hu₀, huₙ⟩)
    omega
  let s : Finset V := (Finset.range v.length).image v.getVert
  have hy : y ∈ s := Finset.mem_image.2 ⟨0, mem_range.2 hpos, v.getVert_zero⟩
  have hclosed {a z : V} (haz : G.Adj a z) (ha : a ∈ s) : z ∈ s := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    have hib := mem_range.1 hi
    have htwo : ∃ u ∈ s, ∃ u' ∈ s,
        G.Adj (v.getVert i) u ∧ G.Adj (v.getVert i) u' ∧ u ≠ u' := by
      have hsucc : G.Adj (v.getVert i) (v.getVert (i + 1)) := v.adj_getVert_succ hib
      have hsucc_mem : v.getVert (i + 1) ∈ s := by
        by_cases hi' : i + 1 < v.length
        · exact Finset.mem_image.2 ⟨_, mem_range.2 hi', rfl⟩
        · rw [show i + 1 = v.length by omega, v.getVert_length]
          exact hy
      by_cases hi₀ : i = 0
      · subst i
        have he := v.adj_getVert_succ (i := v.length - 1) (by omega)
        rw [show v.length - 1 + 1 = v.length by omega] at he
        have he' : G.Adj (v.getVert 0) (v.getVert (v.length - 1)) := by simpa using he.symm
        exact ⟨_, hsucc_mem, _, Finset.mem_image.2 ⟨_, mem_range.2 (by omega), rfl⟩,
          hsucc, he', hne⟩
      · have he := v.adj_getVert_succ (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at he
        exact ⟨_, hsucc_mem, _, Finset.mem_image.2 ⟨_, mem_range.2 (by omega), rfl⟩,
          hsucc, he.symm, (hnb i (by omega) hib).symm⟩
    obtain ⟨u, hu, u', hu', hau, hau', huu'⟩ := htwo
    by_cases hz : z = u
    · exact hz ▸ hu
    by_cases hz' : z = u'
    · exact hz' ▸ hu'
    let e : Fin 3 → G.neighborSet (v.getVert i) :=
      ![⟨u, hau⟩, ⟨u', hau'⟩, ⟨z, haz⟩]
    have hInj : Function.Injective e := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [e, Subtype.ext_iff]
    have hc := Fintype.card_le_of_injective e hInj
    simp [hdeg] at hc
    omega
  have hmem (z : V) : z ∈ s := by
    obtain ⟨p⟩ := hconn z y
    exact propagate_backwards _ (fun {_ _} e hp => hclosed e.symm hp) p hy
  exact (Set.finite_univ_iff.1 (Set.Finite.subset s.finite_toSet (fun z _ => hmem z))).false

private def HasForwardCycle (L : ℕ) (e : G.Dart) : Prop :=
  ∃ w : G.Walk e.snd e.snd,
    0 < w.length ∧ w.length ≤ L ∧ NoBacktrack w ∧ w.getVert 1 ≠ e.fst

private lemma shortCycle_cases {L : ℕ} {e : G.Dart} (h : OnShortNontrivialCycle G L e.snd) :
    HasForwardCycle L e ∨ OnShortNontrivialCycle G (L-1) e.fst := by
  obtain ⟨w, hw, hL, hn⟩ := h
  by_cases he : w.getVert 1 = e.fst
  · by_cases he' : w.getVert (w.length - 1) = e.fst
    · obtain ⟨v, hv, hv₀, hvb⟩ := trim_closed hw hn (he.trans he'.symm)
      exact Or.inr (he ▸ ⟨v, hv₀, by omega, hvb⟩)
    · exact Or.inl ⟨w.reverse, by simpa using hw, by simpa using hL, noBacktrack_reverse hn,
        by simpa only [SimpleGraph.Walk.getVert_reverse] using he'⟩
  · exact Or.inl ⟨w, hw, hL, hn, he⟩

private noncomputable def dartCost (r : ℝ) (f : V → ℝ) (e : G.Dart) :=
  Real.log r + Real.log (f e.snd) - Real.log (f e.fst)

private lemma dartCost_nonneg {r : ℝ} (hr : 0 < r) {f : V → ℝ}
    (hf : ∀ x, 0 < f x) {e : G.Dart} (he : f e.fst ≤ r * f e.snd) :
    0 ≤ dartCost r f e := by
  rw [dartCost, ← Real.log_mul hr.ne' (hf _).ne', sub_nonneg]
  exact Real.log_le_log (hf _) he

variable [G.LocallyFinite]

private noncomputable def futureCost (G : SimpleGraph V) [G.LocallyFinite] (b : ℕ)
    (c : G.Dart → ℝ) (n : ℕ) : G.Dart → ℝ :=
  ∑ j ∈ range n, (forwardAverage G b ^ (j + 1)) c

private lemma futureCost_nonneg {b : ℕ} {c : G.Dart → ℝ} (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ futureCost G b c n := fun e => by
  simp only [futureCost, Finset.sum_apply, Pi.zero_apply]
  exact sum_nonneg fun j _ => by
    simpa only [map_zero, Pi.zero_apply] using forwardAverage_pow_mono b (j + 1) hc e

private lemma futureCost_step (b : ℕ) (c : G.Dart → ℝ) (n : ℕ) :
    futureCost G b c (n + 1) = forwardAverage G b (c + futureCost G b c n) := by
  rw [futureCost, Finset.sum_range_succ', futureCost, map_add, map_sum]
  simp only [pow_succ' (forwardAverage G b) (_+1), mul_apply_eq_comp]
  exact add_comm _ _

private lemma futureCost_mono {b : ℕ} {c : G.Dart → ℝ} (hc : 0 ≤ c) :
    Monotone (futureCost G b c) := by
  apply monotone_nat_of_le_succ
  intro n e
  simp only [futureCost, Finset.sum_range_succ, Pi.add_apply]
  apply le_add_of_nonneg_right
  simpa only [map_zero, Pi.zero_apply] using forwardAverage_pow_mono b (n + 1) hc e

private lemma le_forwardAverage_of_neighbor {b : ℕ} {g : G.Dart → ℝ} (hg : 0 ≤ g)
    (e : G.Dart) (y : G.neighborSet e.snd) (hy : (y : V) ≠ e.fst) :
    (b : ℝ)⁻¹ * g (dartOfNeighbor e.snd y) ≤ forwardAverage G b g e := by
  classical
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact single_le_sum (fun z _ => hg (dartOfNeighbor e.snd z))
    (by simpa [forwardNeighbors, previousNeighbor, Subtype.ext_iff] using hy)

private lemma futureCost_ge_walk {b : ℕ} (hb : 0 < b)
    {r : ℝ} {f : V → ℝ} (hc : 0 ≤ (dartCost r f : G.Dart → ℝ)) :
    ∀ {x y : V} (w : G.Walk x y) (e : G.Dart), e.snd = x → NoBacktrack w →
      (0 < w.length → w.getVert 1 ≠ e.fst) →
      (b : ℝ)⁻¹ ^ w.length * ((w.length : ℝ) * Real.log r + Real.log (f y) - Real.log (f x))
        ≤ futureCost G b (dartCost r f) w.length e := by
  intro x y w
  induction w with
  | nil =>
    intro e _ _ _
    simp [futureCost]
  | @cons x z y h w ih =>
    intro e he hn hfirst
    have htail : NoBacktrack w := by
      intro i hi hj
      have ht := hn (i + 1) (by omega) (by simpa using Nat.succ_lt_succ hj)
      rw [show i + 1 - 1 = (i - 1) + 1 by omega] at ht
      simpa only [SimpleGraph.Walk.getVert_cons_succ] using ht
    subst x
    let v : G.neighborSet e.snd := ⟨z, h⟩
    let g := dartOfNeighbor e.snd v
    have hv : (v : V) ≠ e.fst := by simpa [v] using hfirst (by simp)
    have hfirst' : 0 < w.length → w.getVert 1 ≠ g.fst := fun hw => by
      have ht := hn 1 (by decide) (by simpa using Nat.succ_lt_succ hw)
      simpa [g, v, dartOfNeighbor, ne_comm] using ht
    have hW := ih g rfl htail hfirst'
    have hN := le_forwardAverage_of_neighbor (b := b)
      (g := dartCost r f + futureCost G b (dartCost r f) w.length)
      (add_nonneg hc (futureCost_nonneg (b := b) hc w.length)) e v hv
    rw [← futureCost_step] at hN
    simp only [SimpleGraph.Walk.length_cons]
    apply le_trans _ hN
    rw [pow_succ, mul_right_comm, Nat.cast_add, Nat.cast_one, mul_comm _ ((b : ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hpow : (b : ℝ)⁻¹ ^ w.length ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb₁)
    have hcost := mul_le_of_le_one_left (hc g) hpow
    change _ ≤ dartCost r f g + futureCost G b (dartCost r f) w.length g
    have heq :
        ((w.length : ℝ) + 1) * Real.log r + Real.log (f y) - Real.log (f e.snd) =
          dartCost r f g +
            ((w.length : ℝ) * Real.log r + Real.log (f y) - Real.log (f z)) := by
      dsimp [dartCost, g, v, dartOfNeighbor]
      ring
    rw [heq, mul_add]
    exact add_le_add hcost hW

private lemma flag_le_cost_add_previous {b L : ℕ} (hb : 0 < b)
    {r : ℝ} (hr : 1 < r) {f : V → ℝ} (hc : 0 ≤ (dartCost r f : G.Dart → ℝ)) :
    headValues (flag (OnShortNontrivialCycle G L)) ≤
      ((b : ℝ)^L / Real.log r) • futureCost G b (dartCost r f) L +
        tailValues (flag (OnShortNontrivialCycle G (L-1))) := by
  classical
  intro e
  have hlog := Real.log_pos hr
  have hconst : 0 ≤ (b : ℝ)^L / Real.log r := by positivity
  have hcost := mul_nonneg hconst (futureCost_nonneg (b := b) hc L e)
  change flag _ e.snd ≤ (b : ℝ)^L / Real.log r * futureCost G b (dartCost r f) L e +
    flag _ e.fst
  by_cases hh : OnShortNontrivialCycle G L e.snd
  · rw [flag, ite_eq_left hh]
    rcases shortCycle_cases hh with ⟨w, hw, hL, hn, he⟩ | ht
    · have hbound := futureCost_ge_walk hb hc w e rfl hn fun _ => he
      have hp := futureCost_mono (b := b) hc hL e
      have hfrac : (b : ℝ)⁻¹ ^ L * Real.log r ≤ futureCost G b (dartCost r f) L e := by
        apply le_trans _ (hbound.trans hp)
        rw [add_sub_cancel_right]
        have hpow : (b : ℝ)⁻¹ ^ L ≤ (b : ℝ)⁻¹ ^ w.length :=
          pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hb)) hL
        calc
          _ ≤ (b : ℝ)⁻¹ ^ w.length * Real.log r := mul_le_mul_of_nonneg_right hpow hlog.le
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left hlog.le (by exact_mod_cast hw)) (by positivity)
      refine le_trans ?_ (le_add_of_nonneg_right (flag_nonneg _ _))
      have hh' := mul_le_mul_of_nonneg_left hfrac hconst
      convert hh' using 1
      rw [inv_pow]
      field_simp
    · rw [flag, ite_eq_left ht]
      exact le_add_of_nonneg_left hcost
  · rw [flag, ite_eq_right hh]
    exact add_nonneg hcost (flag_nonneg _ _)

end ShortCycles


section AccumulatedVisits

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

private lemma nonbacktrackingAverage_const {b : ℕ} (hb : 0 < b)
    (hd : ∀ x, Fintype.card (G.neighborSet x) = b + 1) (o : V) (n : ℕ) (c : ℝ) :
    nonbacktrackingAverage G b o n (fun _ => c) = c := by
  cases n with
  | zero => rfl
  | succ n => exact dartExpectation_const hb hd n o c

private lemma nonbacktrackingAverage_mono (b : ℕ) (o : V) (n : ℕ) {f g : V → ℝ} (h : f ≤ g) :
    nonbacktrackingAverage G b o n f ≤ nonbacktrackingAverage G b o n g := by
  cases n with
  | zero => exact h o
  | succ n => exact dartExpectation_mono (fun e => h e.snd)

private lemma nonbacktracking_scaled_bound {b : ℕ} (hb : 0 < b)
    (hd : ∀ x, Fintype.card (G.neighborSet x) = b + 1)
    {r : ℝ} (hr : 0 < r) (hsq : r ^ 2 = b) {f : V → ℝ}
    (hf₀ : ∀ x, 0 < f x) (hf : ∀ x, adjacency G f x ≤ 2 * r * f x) (o : V) (n : ℕ) :
    r ^ n * nonbacktrackingAverage G b o n f ≤ ((n : ℝ) + 1) * f o := by
  let a := fun k => r ^ k * nonbacktrackingAverage G b o k f
  have hconc (k : ℕ) : a (k + 2) + a k ≤ 2 * a (k + 1) := by
    have h := nonbacktrackingAverage_mono (G := G) b o (k + 1)
      (g := (2 * r) • f) hf
    rw [map_smul, smul_eq_mul, nonbacktracking_recurrence hb hd] at h
    have hh := mul_le_mul_of_nonneg_left h (pow_nonneg hr.le k)
    dsimp [a]
    rw [pow_add r k 2, pow_succ r k, hsq]
    linarith
  have ha₀ : a 0 = f o := by simp [a, nonbacktrackingAverage]
  have ha₁ : a 1 ≤ 2 * f o := by
    have hd₀ : (0 : ℝ) < (b + 1 : ℕ) := by positivity
    have h := hf o
    have he : a 1 = r * ((b + 1 : ℕ) : ℝ)⁻¹ * adjacency G f o := by
      simp [a, nonbacktrackingAverage, dartExpectation_apply, firstAverage_apply,
        dartOfNeighbor, adjacency_apply, mul_assoc]
    rw [he, inv_eq_one_div, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hd₀]
    have h' := mul_le_mul_of_nonneg_left h hr.le
    have he' : r * (2 * r * f o) = 2 * (b : ℝ) * f o := by
      rw [← hsq]
      ring
    rw [he'] at h'
    push_cast
    nlinarith [hf₀ o]
  have h := concave_seq_bound hconc 0 n
  rw [zero_add, zero_add, ha₀] at h
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right ha₁ (f o))
    (Nat.cast_nonneg (α := ℝ) n)
  dsimp [a] at h ⊢
  linarith

private lemma accumulated_cost_bound {b : ℕ} (hb : 0 < b)
    (hd : ∀ x, Fintype.card (G.neighborSet x) = b + 1)
    {r : ℝ} (hr : 0 < r) (hsq : r ^ 2 = b) {f : V → ℝ}
    (hpos : ∀ x, 0 < f x) (hf : ∀ x, adjacency G f x ≤ 2 * r * f x)
    (o : V) (n : ℕ) :
    ∑ j ∈ range n, dartExpectation G b j o (dartCost r f) ≤ Real.log ((n : ℝ) + 1) := by
  let lf := Real.log ∘ f
  let N := nonbacktrackingAverage G b o n
  have hcost (k : ℕ) :
      dartExpectation G b k o (dartCost r f) =
        Real.log r + nonbacktrackingAverage G b o (k + 1) lf -
          nonbacktrackingAverage G b o k lf := by
    change dartExpectation G b k o ((fun _ => Real.log r) + headValues lf - tailValues lf) = _
    rw [map_sub, map_add, dartExpectation_const hb hd, dartExpectation_tail hb hd]
    rfl
  have hsum :
      ∑ j ∈ range n, dartExpectation G b j o (dartCost r f) =
        (n : ℝ) * Real.log r + N lf - lf o := by
    dsimp [N]
    induction n with
    | zero => simp [nonbacktrackingAverage]
    | succ n ih =>
      rw [sum_range_succ, ih, hcost, Nat.cast_succ]
      ring
  rw [hsum]
  let a := (n : ℝ) + 1
  let c := r ^ n / (a * f o)
  let k := Real.log a - (n : ℝ) * Real.log r + lf o - 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := div_pos (pow_pos hr _) (mul_pos ha (hpos o))
  have hpoint (x : V) : lf x ≤ k + c * f x := by
    have he := Real.log_le_sub_one_of_pos (mul_pos hc (hpos x))
    rw [Real.log_mul hc.ne' (hpos x).ne'] at he
    have hlogc : Real.log c = (n : ℝ) * Real.log r - (Real.log a + lf o) := by
      rw [Real.log_div (pow_ne_zero _ hr.ne') (mul_pos ha (hpos o)).ne',
        Real.log_pow, Real.log_mul ha.ne' (hpos o).ne']
      rfl
    rw [hlogc] at he
    dsimp [k, lf] at *
    linarith
  have h := nonbacktrackingAverage_mono (G := G) b o n (g := (fun _ => k) + c • f) hpoint
  rw [map_add, map_smul, nonbacktrackingAverage_const hb hd, smul_eq_mul] at h
  have hbound := nonbacktracking_scaled_bound hb hd hr hsq hpos hf o n
  have hd₀ : 0 < a * f o := mul_pos ha (hpos o)
  have h₁ : c * N f ≤ 1 := by
    dsimp [c, N]
    rw [div_mul_eq_mul_div, div_le_one hd₀]
    exact hbound
  change N lf ≤ k + c * N f at h
  change _ ≤ Real.log a
  dsimp [k] at h
  linarith

private lemma nonbacktracking_shortCycles_bound {b : ℕ} (hb : 0 < b)
    (hd : ∀ x, Fintype.card (G.neighborSet x) = b + 1)
    {r : ℝ} (hr : 1 < r) (hsq : r ^ 2 = b) {f : V → ℝ}
    (hpos : ∀ x, 0 < f x) (hf : ∀ x, adjacency G f x ≤ 2 * r * f x) (o : V) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ∑ j ∈ range (n + 1), nonbacktrackingAverage G b o j (flag (OnShortNontrivialCycle G L)) ≤
        C * Real.log ((n : ℝ) + L + 2) := by
  have hr₀ := zero_lt_one.trans hr
  let cost : G.Dart → ℝ := dartCost r f
  have hc : 0 ≤ cost := fun e =>
    dartCost_nonneg hr₀ hpos (edge_ratio_of_superharmonic hb hd hr₀ hsq hpos hf e)
  let T := fun j => dartExpectation G b j o cost
  have hT : ∀ j, 0 ≤ T j := fun j => by
    simpa [T] using dartExpectation_mono (b := b) (n := j) (o := o) hc
  have hsum (n : ℕ) : ∑ j ∈ range n, T j ≤ Real.log ((n : ℝ) + 1) :=
    accumulated_cost_bound hb hd hr₀ hsq hpos hf o n
  induction L with
  | zero =>
    refine ⟨1, zero_lt_one, fun n => ?_⟩
    have he : flag (OnShortNontrivialCycle G 0) = (0 : V → ℝ) := by
      classical
      ext x
      have hn : ¬ OnShortNontrivialCycle G 0 x := by
        rintro ⟨w, hw, hl, _⟩
        omega
      simp [flag, hn]
    simpa [he] using Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] :
      1 ≤ (n : ℝ) + 2)
  | succ L ih =>
    obtain ⟨C, hC, hprior⟩ := ih
    let K := (b : ℝ) ^ (L+1) / Real.log r
    have hK : 0 ≤ K := div_nonneg (by positivity) (Real.log_pos hr).le
    refine ⟨(Real.log 2)⁻¹ + K * (L+1) + C, by positivity, fun n => ?_⟩
    let q := fun j => nonbacktrackingAverage G b o j (flag (OnShortNontrivialCycle G (L+1)))
    let q' := fun j => nonbacktrackingAverage G b o j (flag (OnShortNontrivialCycle G L))
    have hstep (j : ℕ) : q (j + 1) ≤ K * (∑ i ∈ range (L+1), T (j + (i + 1))) + q' j := by
      have h := dartExpectation_mono (b := b) (n := j) (o := o)
        (flag_le_cost_add_previous (L := L+1) hb hr hc)
      change q (j + 1) ≤ _ at h
      rw [map_add, map_smul, smul_eq_mul, Nat.add_sub_cancel, dartExpectation_tail hb hd,
        futureCost, map_sum] at h
      simpa [K, q', T, dartExpectation_apply, pow_add, mul_apply_eq_comp] using h
    have hblock (i : ℕ) (hi : i ∈ range (L+1)) :
        ∑ j ∈ range n, T (j + (i + 1)) ≤ Real.log ((n : ℝ) + (L+1 : ℕ) + 2) := by
      calc
        _ ≤ ∑ j ∈ range (n + (i + 1)), T j := by
          rw [add_comm n, sum_range_add]
          simp only [add_comm (i + 1)]
          exact le_add_of_nonneg_left (sum_nonneg fun j _ => hT j)
        _ ≤ Real.log ((n : ℝ) + (L+1 : ℕ) + 2) := (hsum _).trans
          (Real.log_le_log (by positivity) (by
            have hi' : (i : ℝ) ≤ L := by exact_mod_cast (Nat.lt_succ_iff.1 (mem_range.1 hi))
            push_cast
            linarith))
    have hdouble :
        ∑ j ∈ range n, ∑ i ∈ range (L+1), T (j + (i + 1)) ≤
          ((L+1 : ℕ) : ℝ) * Real.log ((n : ℝ) + (L+1 : ℕ) + 2) := by
      rw [sum_comm]
      exact (sum_le_sum hblock).trans_eq (by simp)
    have hprior' : ∑ j ∈ range n, q' j ≤ C * Real.log ((n : ℝ) + (L+1 : ℕ) + 2) := by
      have hnon (j : ℕ) : 0 ≤ q' j := by
        simpa [q'] using (map_zero (nonbacktrackingAverage G b o j)).ge.trans
          (nonbacktrackingAverage_mono (G := G) b o j (f := 0)
            (flag_nonneg (OnShortNontrivialCycle G L)))
      calc
        _ ≤ ∑ j ∈ range (n + 1), q' j := by
          rw [sum_range_succ]
          exact le_add_of_nonneg_right (hnon _)
        _ ≤ _ := (hprior n).trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by positivity) (by push_cast; linarith)) hC.le)
    have hroot : q 0 ≤ (Real.log 2)⁻¹ * Real.log ((n : ℝ) + (L+1 : ℕ) + 2) := by
      refine (flag_le_one _ o).trans ?_
      calc
        1 = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ (by positivity)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) L]))
          (by positivity)
    change ∑ j ∈ range (n + 1), q j ≤ _
    rw [sum_range_succ']
    have h := sum_le_sum (s := range n) (fun j _ => hstep j)
    rw [sum_add_distrib, ← mul_sum] at h
    have hK' := mul_le_mul_of_nonneg_left hdouble hK
    push_cast at hK' hprior' hroot ⊢
    nlinarith

end AccumulatedVisits

section Smoothing

private noncomputable def homogeneousStep {M : ℕ} (p : ℝ) :
    (ZMod M → ℝ) →ₗ[ℝ] ZMod M → ℝ where
  toFun f z := p * f (z - 1) + (1 - p) * f (z + 1)
  map_add' f g := by ext; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma homogeneousStep_apply {M : ℕ} (p : ℝ) (f : ZMod M → ℝ) (z : ZMod M) :
    homogeneousStep p f z = p * f (z - 1) + (1 - p) * f (z + 1) := rfl

private lemma homogeneousStep_pow_bounds {M : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f : ZMod M → ℝ} (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (n : ℕ) (z : ZMod M) :
    0 ≤ (homogeneousStep p ^ n) f z ∧ (homogeneousStep p ^ n) f z ≤ 1 := by
  induction n generalizing z with
  | zero => simpa using hf z
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, homogeneousStep_apply]
    have hq : 0 ≤ 1 - p := sub_nonneg.2 hp'
    refine ⟨add_nonneg (mul_nonneg hp (ih _).1) (mul_nonneg hq (ih _).1), ?_⟩
    have h := add_le_add (mul_le_mul_of_nonneg_left (ih (z - 1)).2 hp)
      (mul_le_mul_of_nonneg_left (ih (z + 1)).2 hq)
    linarith

private lemma sum_translate {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (a : ZMod M) :
    (∑ z, f (z + a)) = ∑ z, f z :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

private lemma homogeneousStep_sum {M : ℕ} [NeZero M] (p : ℝ) (f : ZMod M → ℝ) :
    ∑ z, homogeneousStep p f z = ∑ z, f z := by
  simp only [homogeneousStep_apply, sum_add_distrib, ← mul_sum, sub_eq_add_neg, sum_translate]
  ring

private noncomputable def energy {M : ℕ} [NeZero M] (f : ZMod M → ℝ) : ℝ :=
  ∑ z, f z ^ 2

private def difference {M : ℕ} (f : ZMod M → ℝ) (z : ZMod M) : ℝ :=
  f (z + 2) - f z

private lemma energy_nonneg {M : ℕ} [NeZero M] (f : ZMod M → ℝ) : 0 ≤ energy f :=
  sum_nonneg fun _ _ => sq_nonneg _

private lemma energy_step {M : ℕ} [NeZero M] (p : ℝ) (f : ZMod M → ℝ) :
    energy (homogeneousStep p f) + p * (1 - p) * energy (difference f) = energy f := by
  have hid (z : ZMod M) :
      (homogeneousStep p f z) ^ 2 + p * (1 - p) * (difference f (z - 1)) ^ 2 =
        p * (f (z - 1)) ^ 2 + (1 - p) * (f (z + 1)) ^ 2 := by
    rw [homogeneousStep_apply, difference, show z - 1 + 2 = z + 1 by ring]
    ring
  have h := sum_congr (s₁ := univ) rfl (fun z _ => hid z)
  simp only [sum_add_distrib, ← mul_sum, sub_eq_add_neg] at h
  rw [sum_translate (fun z => difference f z ^ 2) (-1),
    sum_translate (fun z => f z ^ 2) (-1), sum_translate (fun z => f z ^ 2) 1] at h
  dsimp [energy]
  linarith

private lemma difference_step {M : ℕ} (p : ℝ) (f : ZMod M → ℝ) :
    difference (homogeneousStep p f) = homogeneousStep p (difference f) := by
  ext z
  simp only [difference, homogeneousStep_apply]
  rw [show z + 2 - 1 = z - 1 + 2 by ring, show z + 2 + 1 = z + 1 + 2 by ring]
  ring

private lemma energy_pow_step {M : ℕ} [NeZero M] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f : ZMod M → ℝ) (n : ℕ) :
    energy ((homogeneousStep p ^ n) f) +
      (n : ℝ) * (p * (1 - p)) * energy (difference ((homogeneousStep p ^ n) f)) ≤ energy f := by
  have hc : 0 ≤ p * (1 - p) := mul_nonneg hp (sub_nonneg.2 hp')
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ]
    let g := (homogeneousStep p ^ n) f
    have H := energy_step p g
    have H' := energy_step p (difference g)
    have hn : energy (difference (homogeneousStep p g)) ≤ energy (difference g) := by
      rw [difference_step]
      exact (le_add_of_nonneg_right (mul_nonneg hc (energy_nonneg _))).trans_eq H'
    calc
      _ ≤ energy (homogeneousStep p g) +
          ((n : ℝ) + 1) * (p * (1 - p)) * energy (difference g) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hn (by positivity :
          0 ≤ ((n : ℝ) + 1) * (p * (1 - p)))) _
      _ = energy g + (n : ℝ) * (p * (1 - p)) * energy (difference g) := by linarith
      _ ≤ _ := ih

private lemma cyclic_profile_bound {k : ℕ} (g : ZMod (2 * k + 1) → ℝ) (hg : ∀ z, 0 ≤ g z)
    {S δ : ℝ} (hS : ∑ z, g z ≤ S) (hδ : 0 ≤ δ)
    (hgrad : ∀ z, (difference g z) ^ 2 ≤ δ ^ 2) (x : ZMod (2 * k + 1)) :
    g x ^ 2 ≤ (S / (2 * k + 1 : ℕ)) ^ 2 + 2*S*δ := by
  let M := 2 * k + 1
  have hM : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
  have hS₀ : 0 ≤ S := (sum_nonneg fun z _ => hg z).trans hS
  obtain ⟨y, hy⟩ : ∃ y, g y ≤ S / (M : ℝ) := by
    obtain ⟨y, hy, hmin⟩ := exists_min_image univ g Finset.univ_nonempty
    refine ⟨y, (le_div_iff₀ hM).2 ?_⟩
    have h := (sum_le_sum fun z _ => hmin z (mem_univ z) :
      ∑ _ : ZMod M, g y ≤ ∑ z, g z).trans hS
    simpa [mul_comm] using h
  have htwo : (2 : ZMod M) * (-(k : ZMod M)) = 1 := by
    have h := ZMod.natCast_self M
    push_cast [M] at h
    linear_combination -h
  let orbit (i : ℕ) : ZMod M := x + 2 * (i : ZMod M)
  let j : ZMod M := -(k : ZMod M) * (y - x)
  have hj : orbit j.val = y := by
    dsimp [orbit]
    rw [ZMod.natCast_zmod_val]
    dsimp [j]
    rw [← mul_assoc, htwo, one_mul]
    ring
  have hinj {a b : ℕ} (ha : a < M) (hb : b < M) (h : orbit a = orbit b) : a = b := by
    have he := add_left_cancel h
    have hz := congrArg (fun z : ZMod M => -(k : ZMod M) * z) he
    simp only [← mul_assoc, mul_comm (-(k : ZMod M)) 2, htwo, one_mul] at hz
    simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val hz
  have hsum (s : ℕ) (hs : s ≤ M) : ∑ i ∈ range s, g (orbit i) ≤ S := by
    classical
    rw [← Finset.sum_image (fun a ha b hb h =>
      hinj ((mem_range.1 ha).trans_le hs) ((mem_range.1 hb).trans_le hs) h)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hg z).trans hS
  have hsum' : ∑ i ∈ range j.val, g (orbit (i + 1)) ≤ S := by
    have hj' := hsum (j.val + 1) (ZMod.val_lt j)
    rw [sum_range_succ'] at hj'
    linarith [hg (orbit 0)]
  have htel (s : ℕ) : g x ^ 2 - g (orbit s) ^ 2 =
      ∑ i ∈ range s, (g (orbit i) ^ 2 - g (orbit (i + 1)) ^ 2) := by
    induction s with
    | zero => simp [orbit]
    | succ s ih => rw [sum_range_succ, ← ih]; ring
  have hsq : g y ^ 2 ≤ (S/(M : ℝ)) ^ 2 := pow_le_pow_left₀ (hg y) hy 2
  have hlocal (i : ℕ) :
      g (orbit i) ^ 2 - g (orbit (i + 1)) ^ 2 ≤ δ * (g (orbit i) + g (orbit (i + 1))) := by
    have h := hgrad (orbit i)
    have he : orbit (i + 1) = orbit i + 2 := by dsimp [orbit]; push_cast; ring
    rw [difference, ← he] at h
    have ha : g (orbit i) - g (orbit (i + 1)) ≤ δ := by
      by_contra! hbad
      have hp := mul_pos (sub_pos.2 hbad) (by linarith : 0 < g (orbit i) - g (orbit (i + 1))+δ)
      nlinarith
    have hh := mul_le_mul_of_nonneg_right ha (add_nonneg (hg (orbit i)) (hg (orbit (i + 1))))
    nlinarith
  have H := sum_le_sum (s := range j.val) (fun i _ => hlocal i)
  rw [← mul_sum, sum_add_distrib, ← htel, hj] at H
  have HS := mul_le_mul_of_nonneg_left
    (add_le_add (hsum j.val (ZMod.val_lt j).le) hsum') hδ
  change g x ^ 2 ≤ (S / (M : ℝ)) ^ 2 + 2*S*δ
  nlinarith

private lemma homogeneous_smoothing {k n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) {f : ZMod (2 * k + 1) → ℝ}
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) {S : ℝ} (hS₀ : 0 ≤ S) (hS : ∑ z, f z ≤ S)
    (x : ZMod (2 * k + 1)) :
    ((homogeneousStep p ^ n) f x) ^ 2 ≤
      (S / (2 * k + 1 : ℕ)) ^ 2 + 2 * Real.sqrt (S^3 / ((n : ℝ) * (p * (1 - p)))) := by
  let g := (homogeneousStep p ^ n) f
  have hmass (m : ℕ) : ∑ z, (homogeneousStep p ^ m) f z = ∑ z, f z := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, homogeneousStep_sum, ih]
  have hg (z) : 0 ≤ g z := (homogeneousStep_pow_bounds hp.le hp'.le hf n z).1
  have hE : energy f ≤ S := (sum_le_sum (fun z _ => by
      nlinarith [(hf z).1, (hf z).2, mul_nonneg (hf z).1 (sub_nonneg.2 (hf z).2)])).trans hS
  let a := (n : ℝ) * (p * (1 - p))
  have ha : 0 < a := by dsimp [a]; positivity
  have hstep := (energy_pow_step hp.le hp'.le f n).trans hE
  have hD : energy (difference g) ≤ S/a := (le_div_iff₀ ha).2 (by
    have := energy_nonneg g
    dsimp [a, g] at *
    nlinarith)
  have hδ : 0 ≤ S/a := div_nonneg hS₀ ha.le
  have h := cyclic_profile_bound g hg ((hmass n).trans_le hS) (Real.sqrt_nonneg (S/a))
    (fun z => by
      rw [Real.sq_sqrt hδ]
      exact (single_le_sum (f := fun z => difference g z ^ 2)
        (fun z _ => sq_nonneg _) (mem_univ z)).trans hD) x
  have he : S * Real.sqrt (S/a) = Real.sqrt (S^3 / a) := by
    rw [show S^3 / a = S^2 * (S/a) by ring, Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS₀]
  change g x ^ 2 ≤ _
  rw [← he]
  linarith

end Smoothing

section RadialWalk

private def radialStep (p : ℝ) : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ where
  toFun f
    | 0 => f 1
    | k + 1 => p * f k + (1 - p) * f (k + 2)
  map_add' f g := by
    ext n
    cases n with
    | zero => rfl
    | succ n =>
      change p * (f n + g n) + (1 - p) * (f (n + 2) + g (n + 2)) = _
      change _ = (p * f n + (1 - p) * f (n + 2)) + (p * g n + (1 - p) * g (n + 2))
      ring
  map_smul' c f := by
    ext n
    cases n with
    | zero => rfl
    | succ n =>
      change p * (c * f n) + (1 - p) * (c * f (n + 2)) =
        c * (p * f n + (1 - p) * f (n + 2))
      ring

private lemma radialStep_zero (p : ℝ) (f : ℕ → ℝ) : radialStep p f 0 = f 1 := rfl

private lemma radialStep_succ (p : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    radialStep p f (n + 1) = p * f n + (1 - p) * f (n + 2) := rfl

private lemma radialStep_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f g : ℕ → ℝ} (h : f ≤ g) : radialStep p f ≤ radialStep p g := by
  intro n
  cases n with
  | zero => exact h 1
  | succ n =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h n) hp)
      (mul_le_mul_of_nonneg_left (h (n + 2)) (sub_nonneg.2 hp'))

private lemma radial_pow_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (m : ℕ) {f g : ℕ → ℝ} (h : f ≤ g) : (radialStep p ^ m) f ≤ (radialStep p ^ m) g := by
  induction m with
  | zero => simpa using h
  | succ m ih => simpa only [pow_succ', mul_apply_eq_comp] using radialStep_mono hp hp' ih

private lemma radial_pow_const (p c : ℝ) (m : ℕ) :
    (radialStep p ^ m) (fun _ => c) = fun _ => c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    ext n
    cases n with
    | zero => rfl
    | succ n => simp only [radialStep_succ]; ring

private lemma radial_pow_congr (p : ℝ) {f g : ℕ → ℝ} (m x : ℕ)
    (h : ∀ k ≤ x + m, f k = g k) : (radialStep p ^ m) f x = (radialStep p ^ m) g x := by
  induction m generalizing x with
  | zero => simpa using h x (Nat.le_add_right _ _)
  | succ m ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    cases x with
    | zero => exact ih 1 (fun k hk => h k (by omega))
    | succ x =>
      simp only [radialStep_succ]
      rw [ih x (fun k hk => h k (by omega)), ih (x + 2) (fun k hk => h k (by omega))]

private lemma radial_return_bound {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ m, (radialStep p ^ m) (flag (· = 0)) 0 ≤ ρ ^ m := by
  have hp₁ : p < 1 := hp'.trans (by norm_num)
  let s := (2 * (1 - p))⁻¹
  let ρ := 2 * p * (1 - p) + 1 / 2
  have hs : 0 < s := inv_pos.2 (by positivity)
  have hs₁ : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hρ₀ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ < 1 := by
    dsimp [ρ]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hp'.ne)]
  let w := fun k : ℕ => s ^ k
  have hδ : flag (· = 0) ≤ w := by
    classical
    intro k
    by_cases hk : k = 0
    · simp [hk, flag, w]
    · simp [flag, hk, w, pow_nonneg hs.le]
  have hρ : radialStep p w ≤ ρ • w := by
    have hEq : ρ = p / s + (1 - p) * s := by
      dsimp [ρ, s]
      field_simp
    have hEq' : ρ * s = p + (1 - p) * s ^ 2 := by
      rw [hEq, add_mul, div_mul_cancel₀ _ hs.ne']
      ring
    intro k
    change radialStep p w k ≤ ρ * s ^ k
    cases k with
    | zero =>
      simp only [radialStep_zero, w, pow_one, pow_zero, mul_one]
      have HH : s * s ≤ 1 := by nlinarith
      apply (mul_le_mul_iff_of_pos_right hs).1
      rw [hEq']
      nlinarith [mul_nonneg hp.le (sub_nonneg.2 HH)]
    | succ k =>
      simp only [radialStep_succ, w]
      rw [pow_add s k 2, pow_succ s k]
      nlinarith only [congrArg (fun x => s ^ k * x) hEq']
  have hpow (m : ℕ) : (radialStep p ^ m) w ≤ (ρ^m) • w := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ, ← smul_smul]
      exact (radialStep_mono hp.le hp₁.le ih).trans (by
        rw [map_smul]
        exact fun k => mul_le_mul_of_nonneg_left (hρ k) (pow_nonneg hρ₀ _))
  refine ⟨ρ, hρ₀, hρ₁, fun m => ?_⟩
  have H := (radial_pow_mono hp.le hp₁.le m hδ).trans (hpow m) 0
  simpa [w] using H

private lemma radial_lift_step {M : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f : ZMod M → ℝ} (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    radialStep p (fun n => f (n : ZMod M)) ≤
      (fun n : ℕ => homogeneousStep p f (n : ZMod M)) + flag (· = 0) := by
  classical
  intro n
  cases n with
  | zero =>
    simp only [radialStep_zero, Pi.add_apply, homogeneousStep_apply, Nat.cast_zero,
      zero_add, zero_sub, Nat.cast_one, flag, ite_true]
    have h := mul_nonneg hp (hf (-1)).1
    nlinarith [mul_nonneg hp (sub_nonneg.2 (hf 1).2), hp']
  | succ n =>
    simp only [radialStep_succ, Pi.add_apply, homogeneousStep_apply, flag,
      Nat.succ_ne_zero, ite_false, add_zero, Nat.cast_succ, add_sub_cancel_right]
    rw [show (n : ZMod M) + 1 + 1 = (n : ZMod M) + 2 by ring]

private lemma radial_lift_pow {M : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f : ZMod M → ℝ} (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (m : ℕ) :
    (radialStep p ^ m) (fun n => f (n : ZMod M)) ≤
      (fun n : ℕ => (homogeneousStep p ^ m) f (n : ZMod M)) +
        ∑ j ∈ range m, (radialStep p ^ j) (flag (· = 0)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    apply (radialStep_mono hp hp' ih).trans
    rw [map_add, map_sum, pow_succ' (homogeneousStep p), mul_apply_eq_comp, sum_range_succ']
    simp_rw [← mul_apply_eq_comp, ← pow_succ']
    simp only [pow_zero, one_apply_eq_self]
    intro n
    have H := radial_lift_step hp hp' (homogeneousStep_pow_bounds hp hp' hf m) n
    simp only [Pi.add_apply, pow_succ' (homogeneousStep p) m, mul_apply_eq_comp] at H ⊢
    linarith

private lemma sum_cyclic_cutoff {q : ℕ → ℝ} (n : ℕ) :
    (∑ z : ZMod (2 * n + 1), if z.val ≤ n then q z.val else 0) =
      ∑ i ∈ range (n + 1), q i := by
  classical
  let s := (range (n + 1)).image (fun k : ℕ => (k : ZMod (2 * n + 1)))
  rw [← sum_subset (show s ⊆ univ from subset_univ _) (fun z _ hz => ?_)]
  · rw [sum_image (fun a ha b hb h => ?_)]
    · apply sum_congr rfl
      intro i hi
      rw [ZMod.val_natCast_of_lt (by have := mem_range.1 hi; omega), ite_eq_left (by
        have := mem_range.1 hi
        omega)]
    · have h' := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (by have := mem_range.1 ha; omega),
        ZMod.val_natCast_of_lt (by have := mem_range.1 hb; omega)] at h'
  · apply ite_eq_right
    intro h
    exact hz (mem_image.2 ⟨z.val, mem_range.2 (by omega), ZMod.natCast_zmod_val z⟩)

private lemma tendsto_cubed_log_div (a : ℝ) :
    Tendsto (fun m : ℕ => Real.log ((m : ℝ) + a) ^ 3 / (m : ℝ)) atTop (nhds 0) := by
  have htop : Tendsto (fun m : ℕ => (m : ℝ) + a) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).tendsto_div_nhds_zero.comp htop
  have hrat : Tendsto (fun m : ℕ => ((m : ℝ) + a) / (m : ℝ)) atTop (nhds 1) := by
    have hi := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop)
    refine (by simpa using tendsto_const_nhds.add (hi.const_mul a) :
      Tendsto (fun m : ℕ => 1 + a * (m : ℝ)⁻¹) atTop (nhds 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  have hh := h.mul hrat
  rw [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  simp only [Function.comp_apply, id_eq]
  by_cases hs : (m : ℝ) + a = 0
  · simp [hs]
  · field_simp

private lemma radial_tendsto_zero {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    {q : ℕ → ℝ} (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1) {C a : ℝ} (hC : 0 < C)
    (hsum : ∀ n : ℕ, ∑ k ∈ range (n + 1), q k ≤ C * Real.log ((n : ℝ) + a)) :
    Tendsto (fun n => (radialStep p ^ n) q 0) atTop (nhds 0) := by
  have hp₁ : p < 1 := hp'.trans (by norm_num)
  obtain ⟨ρ, hρ₀, hρ₁, hρ⟩ := radial_return_bound hp hp'
  refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le ?_,
    fun ε hε => ?_⟩
  · have H := radial_pow_mono hp.le hp₁.le n (f := 0) (fun k => (hq k).1) 0
    simpa using H
  have hε₀ : 0 < ε/2 := half_pos hε
  have hgeo : Tendsto (fun j : ℕ => ρ^j / (1-ρ)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).div_const (1-ρ)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hgeo.eventually (eventually_lt_nhds hε₀))
  let S := fun m : ℕ => C * Real.log ((m : ℝ) + ((K : ℝ) + a))
  have hS₁ : ∀ᶠ m in atTop, 1 ≤ S m := by
    have hh : Tendsto (fun m : ℕ => Real.log ((m : ℝ) + ((K : ℝ) + a))) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    filter_upwards [hh.eventually (eventually_ge_atTop (1/C))] with m hm
    exact (div_le_iff₀ hC).1 hm |>.trans_eq (mul_comm _ _)
  let A := fun m : ℕ => S m ^ 3 / (m : ℝ)
  have hA : Tendsto A atTop (nhds 0) := by
    simpa [A, S, mul_pow, mul_div_assoc] using
      (tendsto_cubed_log_div ((K : ℝ) + a)).const_mul (C^3)
  let D := fun m : ℕ => A m + 2 * Real.sqrt (A m / (p * (1 - p)))
  have hD : Tendsto D atTop (nhds 0) := by
    simpa [D] using hA.add ((Real.continuous_sqrt.continuousAt.tendsto.comp
      (hA.div_const (p * (1 - p)))).const_mul (2 : ℝ))
  have hDs : Tendsto (fun m => Real.sqrt (D m)) atTop (nhds 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hD
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((hS₁.and (hDs.eventually (eventually_lt_nhds hε₀))).and (eventually_gt_atTop (0 : ℕ)))
  refine eventually_atTop.2 ⟨K+M, fun n hn => ?_⟩
  let m := n-K
  have hnm : K+m = n := by dsimp [m]; omega
  have ⟨⟨hS, hsmall⟩, hm⟩ := hM m (by dsimp [m]; omega)
  let f : ZMod (2 * n + 1) → ℝ := fun z => if z.val ≤ n then q z.val else 0
  have hf (z : ZMod (2 * n + 1)) : 0 ≤ f z ∧ f z ≤ 1 := by
    dsimp [f]
    split
    · exact hq _
    · norm_num
  have hfsum : ∑ z, f z ≤ S m := by
    rw [show (∑ z, f z) = _ from sum_cyclic_cutoff n]
    apply (hsum n).trans_eq
    have he : (n : ℝ) + a = (m : ℝ) + ((K : ℝ) + a) := by
      have he := congrArg (fun x : ℕ => (x : ℝ)) hnm
      push_cast at he
      linarith
    change C * Real.log ((n : ℝ) + a) = C * Real.log ((m : ℝ) + ((K : ℝ) + a))
    rw [he]
  have hsmall' (z : ZMod (2 * n + 1)) : (homogeneousStep p ^ m) f z ≤ Real.sqrt (D m) := by
    have h := homogeneous_smoothing hm hp hp₁ hf (zero_le_one.trans hS) hfsum z
    have hM' : (m : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      have hmn : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
      nlinarith
    have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
    have H : (S m / (2 * n + 1 : ℕ)) ^ 2 ≤ A m := by
      change _ ≤ S m ^ 3 / (m : ℝ)
      rw [div_pow, div_le_div_iff₀ (by positivity) hm₀]
      calc
        _ ≤ S m ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hM' (sq_nonneg _)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          nlinarith [mul_nonneg (sq_nonneg (S m)) (sub_nonneg.2 hS)]
    apply Real.le_sqrt_of_sq_le
    have H' := add_le_add_left H (2*Real.sqrt (S m ^ 3 / ((m : ℝ) * (p * (1 - p)))))
    exact h.trans (by simpa [D, A, div_div] using H')
  have hcongr :
      (radialStep p ^ n) q 0 = (radialStep p ^ n) (fun j => f (j : ZMod (2 * n + 1))) 0 := by
    apply radial_pow_congr
    intro j hj
    rw [show f (j : ZMod (2 * n + 1)) = q j by
      dsimp [f]
      rw [ZMod.val_natCast_of_lt (by omega), ite_eq_left (by omega)]]
  have hpow := congrArg (fun j => radialStep p ^ j) hnm.symm
  rw [hcongr, hpow, pow_add, mul_apply_eq_comp]
  have hcmp := radial_pow_mono hp.le hp₁.le K (radial_lift_pow hp.le hp₁.le hf m) 0
  simp only [map_add, map_sum, Pi.add_apply, Finset.sum_apply] at hcmp
  apply lt_of_le_of_lt hcmp
  have hfirst : (radialStep p ^ K)
      (fun j : ℕ => (homogeneousStep p ^ m) f (j : ZMod (2 * n + 1))) 0 ≤ Real.sqrt (D m) := by
    have hfirst := radial_pow_mono hp.le hp₁.le K (fun j => hsmall' j) 0
    simpa only [radial_pow_const] using hfirst
  have htail :
      ∑ j ∈ range m, (radialStep p ^ K) ((radialStep p ^ j) (flag (· = 0))) 0 ≤
        ρ ^ K / (1-ρ) := by
    simp_rw [← mul_apply_eq_comp, ← pow_add]
    calc
      _ ≤ ∑ j ∈ range m, ρ^(K+j) := sum_le_sum fun j _ => hρ _
      _ = ρ^K * (∑ j ∈ range m, ρ^j) := by simp only [pow_add, mul_sum]
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ₀ _)
        have hs := summable_geometric_of_lt_one hρ₀ hρ₁
        exact (hs.sum_le_tsum (range m) (fun j _ => pow_nonneg hρ₀ j)).trans_eq
          (tsum_geometric_of_lt_one hρ₀ hρ₁)
  linarith [hK K le_rfl]

end RadialWalk

private lemma walkAverage_radial {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {b : ℕ} (hb : 0 < b) (hd : ∀ x, Fintype.card (G.neighborSet x) = b + 1) (o : V)
    (f : V → ℝ) (n : ℕ) :
    (walkAverage G (b + 1) ^ n) f o =
      (radialStep ((b + 1 : ℕ) : ℝ)⁻¹ ^ n) (fun k => nonbacktrackingAverage G b o k f) 0 := by
  let p := (((b + 1 : ℕ) : ℝ))⁻¹
  have hstep (g : V → ℝ) :
      (fun k => nonbacktrackingAverage G b o k (walkAverage G (b + 1) g)) =
        radialStep p (fun k => nonbacktrackingAverage G b o k g) := by
    ext k
    cases k with
    | zero => rfl
    | succ k =>
      change nonbacktrackingAverage G b o (k + 1) (p • adjacency G g) = _
      rw [map_smul, smul_eq_mul, nonbacktracking_recurrence hb hd, radialStep_succ]
      have hp : p * (b : ℝ) = 1 - p := by
        dsimp [p]
        push_cast
        field_simp
        ring
      rw [mul_add, ← mul_assoc, hp]
      ring
  have h (m : ℕ) :
      (fun k => nonbacktrackingAverage G b o k ((walkAverage G (b + 1) ^ m) f)) =
        (radialStep p ^ m) (fun k => nonbacktrackingAverage G b o k f) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, hstep, ih, pow_succ', mul_apply_eq_comp]
  exact congrFun (h n) 0

/--
Resolved true: Lyons and Peres proved that on every infinite Ramanujan graph, for each `L ≥ 1`, the
probability that simple random walk at time `n` lies on a nontrivial cycle of length at most `L`
tends to `0`, without unimodularity or transitivity assumptions. Source: M. Abért, Some questions
(2010), Question 11, https://www.renyi.hu/~abert/questions.pdf; resolution: R. Lyons and Y. Peres,
Cycle density in infinite Ramanujan graphs, Ann. Probab. 43 (2015), 3337-3358, arXiv:1310.0489,
Theorem 1.2: for an infinite Ramanujan graph G and L ≥ 1, lim_{n→∞} q_n = 0, where q_n is the
probability that simple random walk at time n lies on a nontrivial cycle of length at most L,
https://arxiv.org/abs/1310.0489.
-/
public theorem ramanujanShortCycleProbabilityTendsToZero_holds :
    ramanujanShortCycleProbabilityTendsToZero := by
  intro V G d hInf hconn hreg o hR L _
  classical
  let instLocallyFinite : G.LocallyFinite := fun x => (hreg x).1.fintype
  have hdeg (x : V) : Fintype.card (G.neighborSet x) = d := by
    rw [Set.fintypeCard_eq_ncard]
    exact (hreg x).2
  simp_rw [← walkAverage_pow_flag G d (OnShortNontrivialCycle G L)]
  by_cases hd : d ≤ 2
  · have hflag : flag (OnShortNontrivialCycle G L) = (0 : V → ℝ) := by
      ext x
      simp [flag, no_short_cycle_small_degree hd hdeg hconn L]
    simp only [hflag, map_zero, Pi.zero_apply]
    exact tendsto_const_nhds
  obtain ⟨b, rfl⟩ : ∃ b, d = b + 1 := ⟨d - 1, by omega⟩
  have hb : 0 < b := by omega
  obtain ⟨f, hpos, hf⟩ := superharmonic_of_ramanujan (by omega) hdeg hconn hR
  let r := Real.sqrt (b : ℝ)
  have hb' : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hr : 1 < r := by
    apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).2
    simpa using hb'
  have hsq : r^2 = (b : ℝ) := Real.sq_sqrt (by positivity)
  have hf' (x : V) : adjacency G f x ≤ 2 * r * f x := by
    simpa [r, Nat.cast_add, Nat.cast_one] using hf x
  obtain ⟨C, hC, hsum⟩ := nonbacktracking_shortCycles_bound hb hdeg hr hsq hpos hf' o L
  let q := fun k => nonbacktrackingAverage G b o k (flag (OnShortNontrivialCycle G L))
  have hq (k : ℕ) : 0 ≤ q k ∧ q k ≤ 1 := by
    constructor
    · have H := nonbacktrackingAverage_mono (G := G) b o k (f := 0)
        (flag_nonneg (OnShortNontrivialCycle G L))
      simpa [q] using H
    · have H := nonbacktrackingAverage_mono (G := G) b o k
        (g := fun _ => 1) (flag_le_one (OnShortNontrivialCycle G L))
      rwa [nonbacktrackingAverage_const hb hdeg] at H
  have hp : 0 < (((b + 1 : ℕ) : ℝ))⁻¹ := by positivity
  have hp' : (((b + 1 : ℕ) : ℝ))⁻¹ < 1/2 := by
    rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    linarith
  simp_rw [walkAverage_radial hb hdeg o]
  apply radial_tendsto_zero hp hp' hq hC (a := (L : ℝ) + 2)
  intro n
  simpa [q, add_assoc] using hsum n

end MathlibExt.Probability.RamanujanGraphShortCycleDensityAMR11Problem0011Wanted

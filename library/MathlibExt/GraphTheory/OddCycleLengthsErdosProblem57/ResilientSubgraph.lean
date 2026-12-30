/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.GraphTheory.OddCycleLengthsErdosProblem57.Expansion
import Mathlib.Analysis.SpecificLimits.Normed
import MathlibExt.GraphTheory.OddCycleLengthsErdosProblem57.SmallBoundary

/-!
# Resiliently expanding subsets of sets with a large chromatic number

For every `k` there is `n` such that every finite set of vertices whose induced graph is not
`n`-colourable has a subset that is resiliently expanding in a subgraph with a parity colouring
(`exists_resilientlyExpanding`). The subset, its factor `p` and a number `m` satisfy, with `p` for
`n`, the hypotheses of `ResilientlyExpanding.accessibleTriple` and `k < routeScale m p ^ 2`.

Here `|s|` stands for `s.ncard`, which is 0 for an infinite set.
-/

@[expose] public section

open Filter Finset SimpleGraph SimpleGraph.Walk

namespace MathlibExt.GraphTheory.OddCycleLengths

variable {V : Type*} {G : SimpleGraph V} {j k n M : ℕ} {s : Set V} {A B : Set V}

/-! ### Values of the logarithmic scale -/

/-- The inequality $n^2 < 2^{\ell}$ holds for $\ell$ the value of `logScale` at $n$. -/
private lemma sq_lt_two_pow_logScale (n : ℕ) : n ^ 2 < 2 ^ logScale n := by
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n ^ 2)).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold logScale; omega))

/-- The function `logScale` tends to infinity. -/
private lemma tendsto_logScale_atTop : Tendsto logScale atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_ge_atTop (2 ^ b)] with n hn
  have he := sq_lt_two_pow_logScale n
  have hh : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  by_contra! e
  have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) e.le
  omega

/-- The value of `logScale` at $m + n$ exceeds the sum of its values at $m$ and $n$ by at most 6. -/
private lemma logScale_add_le (m n : ℕ) : logScale (m + n) ≤ logScale m + logScale n + 6 := by
  have hh : (m + n) ^ 2 < 2 ^ (logScale m + logScale n + 2) := by
    rw [pow_add]
    have hm := (sq_lt_two_pow_logScale m).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_add_right (logScale m) (logScale n)))
    have hn := (sq_lt_two_pow_logScale n).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_add_left (logScale n) (logScale m)))
    nlinarith [sq_nonneg ((m : ℤ) - n)]
  have he := Nat.log_lt_of_lt_pow' (by omega : logScale m + logScale n + 2 ≠ 0) hh
  unfold logScale at *; omega

/-- The value of `logScale` at $mn$ exceeds the sum of its values at $m$ and $n$ by at most 4. -/
private lemma logScale_mul_le (m n : ℕ) : logScale (m * n) ≤ logScale m + logScale n + 4 := by
  have hh : (m * n) ^ 2 < 2 ^ (logScale m + logScale n) := by
    rw [pow_add, mul_pow]
    exact Nat.mul_lt_mul_of_lt_of_lt (sq_lt_two_pow_logScale m) (sq_lt_two_pow_logScale n)
  have := two_le_logScale m
  have he := Nat.log_lt_of_lt_pow' (by omega : logScale m + logScale n ≠ 0) hh
  unfold logScale at *; omega

/-- The value of `logScale` at $m^n$ is at most $4 + (\ell + 4)n$, for $\ell$ its value at $m$. -/
private lemma logScale_pow_le (m n : ℕ) : logScale (m ^ n) ≤ 4 + (logScale m + 4) * n := by
  induction n with
  | zero => norm_num [logScale]
  | succ n ih => rw [pow_succ, Nat.mul_succ]; have := logScale_mul_le (m ^ n) m; omega

/-! ### Polynomial, polylogarithmic and quasipolynomial bounds -/

/-- The function $x \mapsto x + 2$. -/
private abbrev addTwo (x : ℕ) : ℕ := x + 2

/-- The values of `addTwo` are at least 2. -/
private lemma two_le_addTwo (x : ℕ) : 2 ≤ addTwo x := by unfold addTwo; omega

/-- The function $f$ is bounded by a fixed power of $g$: there is $c$ with $f(n) \le g(n)^c$ for all
$n$. -/
private def PowBounded (g f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ n, f n ≤ (g n) ^ c

/-- The function $f$ is bounded by a fixed power of $n + 2$. -/
private abbrev PolyBounded (f : ℕ → ℕ) := PowBounded addTwo f

/-- The function $f$ is bounded by a fixed power of `logScale n`. -/
private abbrev PolylogBounded (f : ℕ → ℕ) := PowBounded logScale f

/-- The function `logScale (f n)` is bounded by a fixed power of `logScale n`. -/
private abbrev QuasipolyBounded (f : ℕ → ℕ) := PolylogBounded fun n ↦ logScale (f n)

namespace PowBounded

variable {g u v : ℕ → ℕ}

/-- Every function is bounded by its own first power. -/
private lemma refl (g : ℕ → ℕ) : PowBounded g g := ⟨1, by simp⟩

/-- A function below a function that is bounded by a power of $g$ is bounded by a power of $g$. -/
private lemma of_le (h : PowBounded g v) (he : ∀ n, u n ≤ v n) : PowBounded g u := by
  obtain ⟨c, hc⟩ := h; exact ⟨c, fun n ↦ (he n).trans (hc n)⟩

/-- Constant functions are bounded by a power of $g$ if $g \ge 2$. -/
private lemma const (hg : ∀ n, 2 ≤ g n) (k : ℕ) : PowBounded g (fun _ ↦ k) :=
  ⟨k, fun n ↦ (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (hg n) k)⟩

/-- Products of functions that are bounded by powers of $g$ are bounded by a power of $g$. -/
private lemma mul (hu : PowBounded g u) (hv : PowBounded g v) : PowBounded g fun n ↦ u n * v n := by
  obtain ⟨a, ha⟩ := hu; obtain ⟨b, hb⟩ := hv
  exact ⟨a + b, fun n ↦ by rw [pow_add]; exact Nat.mul_le_mul (ha n) (hb n)⟩

/-- Sums of functions that are bounded by powers of $g \ge 2$ are bounded by a power of $g$. -/
private lemma add (hg : ∀ n, 2 ≤ g n) (hu : PowBounded g u) (hv : PowBounded g v) :
    PowBounded g fun n ↦ u n + v n := by
  obtain ⟨a, ha⟩ := hu; obtain ⟨b, hb⟩ := hv
  refine ⟨a + b + 1, fun n ↦ ?_⟩
  rw [pow_succ]
  have h := hg n
  have h1 := (ha n).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h2 := (hb n).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  nlinarith

/-- Fixed powers of a function that is bounded by a power of $g$ are bounded by a power of $g$. -/
private lemma pow (hu : PowBounded g u) (k : ℕ) : PowBounded g fun n ↦ (u n) ^ k := by
  obtain ⟨a, ha⟩ := hu
  exact ⟨a * k, fun n ↦ by rw [pow_mul]; exact Nat.pow_le_pow_left (ha n) _⟩

/-- A function bounded by a power of $v$ is bounded by a power of $g$ if $v$ is. -/
private lemma trans (hu : PowBounded v u) (hv : PowBounded g v) : PowBounded g u := by
  obtain ⟨a, ha⟩ := hu; obtain ⟨b, hb⟩ := hv
  exact ⟨b * a, fun n ↦ by rw [pow_mul]; exact (ha n).trans (Nat.pow_le_pow_left (hb n) _)⟩

/-- If $u$ is polynomially bounded, then `logScale (u n)` is polylogarithmically bounded. -/
private lemma logScale_comp (hu : PolyBounded u) : PolylogBounded (fun n ↦ logScale (u n)) := by
  obtain ⟨c, hc⟩ := hu
  have hbase : PolylogBounded (fun n ↦ logScale (addTwo n)) :=
    ((add two_le_logScale
      ((add two_le_logScale (refl logScale) (const two_le_logScale (logScale 2))))
      (const two_le_logScale 6)).of_le (fun n ↦ logScale_add_le n 2))
  exact (add two_le_logScale (const two_le_logScale 4)
    ((add two_le_logScale hbase (const two_le_logScale 4)).mul
    (const two_le_logScale c))).of_le fun n ↦ (logScale_mono (hc n)).trans (logScale_pow_le _ _)

/-- A polylogarithmically bounded function is less than $n$ for all large $n$. -/
private lemma eventually_lt (hu : PolylogBounded u) : ∀ᶠ n in atTop, u n < n := by
  obtain ⟨c, hc⟩ := hu
  have lim := tendsto_pow_const_div_const_pow_of_one_lt (3 * c) (by norm_num : (1 : ℝ) < 2)
  have h := (lim.comp tendsto_logScale_atTop).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h, eventually_ge_atTop 16] with n hn h16
  change (logScale n : ℝ) ^ (3 * c) / 2 ^ logScale n < 1 at hn
  have hl : (logScale n) ^ (3 * c) < (2 : ℕ) ^ logScale n := by
    rw [div_lt_iff₀ (by positivity), one_mul] at hn
    exact_mod_cast hn
  have hp : (2 : ℕ) ^ logScale n ≤ 16 * n ^ 2 := by
    unfold logScale; rw [pow_add]
    exact Nat.mul_le_mul_left 16 (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : n ≠ 0)))
  rw [mul_comm 3, pow_mul] at hl
  by_contra! he
  have h3 := Nat.pow_le_pow_left (he.trans (hc n)) 3
  nlinarith [Nat.mul_le_mul_right (n ^ 2) h16]

/-- If $u$ is quasipolynomially bounded, then `u (logScale n) < n` for all large $n$. -/
private lemma eventually_lt_comp_logScale (hu : QuasipolyBounded u) :
    ∀ᶠ n in atTop, u (logScale n) < n := by
  filter_upwards [tendsto_logScale_atTop.eventually (eventually_lt hu)] with n hn
  exact lt_of_not_ge fun h ↦ hn.not_ge (logScale_mono h)

end PowBounded

/-- The identity is polynomially bounded. -/
private lemma polyBounded_id : PolyBounded (fun n ↦ n) :=
  (PowBounded.refl addTwo).of_le (fun _ ↦ Nat.le_add_right _ _)

/-- The function `logScale` is polynomially bounded. -/
private lemma polyBounded_logScale : PolyBounded logScale := by
  have h := (PowBounded.refl addTwo).pow 2
  exact ((PowBounded.add two_le_addTwo (PowBounded.const two_le_addTwo 4) h)).of_le fun n ↦
    Nat.add_le_add_left
    ((Nat.log_le_self _ _).trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)) _

/-- Sums of quasipolynomially bounded functions are quasipolynomially bounded. -/
private lemma quasipolyBounded_add {u v : ℕ → ℕ} (hu : QuasipolyBounded u)
    (hv : QuasipolyBounded v) : QuasipolyBounded (fun n ↦ u n + v n) :=
  (PowBounded.add two_le_logScale (PowBounded.add two_le_logScale hu hv)
    (PowBounded.const two_le_logScale 6)).of_le fun _ ↦ logScale_add_le ..

/-- Products of quasipolynomially bounded functions are quasipolynomially bounded. -/
private lemma quasipolyBounded_mul {u v : ℕ → ℕ} (hu : QuasipolyBounded u)
    (hv : QuasipolyBounded v) : QuasipolyBounded (fun n ↦ u n * v n) :=
  (PowBounded.add two_le_logScale (PowBounded.add two_le_logScale hu hv)
    (PowBounded.const two_le_logScale 4)).of_le fun _ ↦ logScale_mul_le ..

/-- A quasipolynomially bounded function to a polylogarithmically bounded power is quasipolynomially
bounded. -/
private lemma quasipolyBounded_pow {u v : ℕ → ℕ} (hu : QuasipolyBounded u) (hv : PolylogBounded v) :
    QuasipolyBounded (fun n ↦ u n ^ v n) :=
  (PowBounded.add two_le_logScale (PowBounded.const two_le_logScale 4)
    ((PowBounded.add two_le_logScale hu
    (PowBounded.const two_le_logScale 4)).mul hv)).of_le fun _ ↦ logScale_pow_le ..

/-! ### The parameters for large sets -/

/-- All large natural numbers are large sizes in the sense of `IsLargeSize`. -/
private lemma eventually_isLargeSize : ∀ᶠ i in atTop, IsLargeSize i := by
  have hs : PolyBounded boundaryCap := by
    refine (PowBounded.add two_le_addTwo ((PowBounded.const two_le_addTwo 400).mul polyBounded_id)
      (PowBounded.const two_le_addTwo 1)).of_le ?_
    exact fun i ↦ Nat.add_le_add_right (Nat.sqrt_le_self _) 1
  have hu : PolylogBounded (fun i ↦ logScale (i ^ 3 + i ^ 2 * boundaryCap i)) :=
    (PowBounded.add two_le_addTwo (polyBounded_id.pow 3)
      ((polyBounded_id.pow 2).mul hs)).logScale_comp
  have sm := PowBounded.eventually_lt ((PowBounded.const two_le_logScale 1000).mul (hu.pow 4))
  filter_upwards [sm, eventually_ge_atTop 1] with i hi hi'
  let l := logScale (i ^ 3 + i ^ 2 * boundaryCap i)
  have sl : boundaryCap i ^ 2 ≤ 1000 * i := by
    have h := Nat.sqrt_le (400 * i)
    unfold boundaryCap
    nlinarith [Nat.le_mul_self (Nat.sqrt (400 * i))]
  change 1000 * l ^ 4 < i at hi
  change l ^ 2 * boundaryCap i < i
  by_contra! hn
  have := Nat.pow_le_pow_left hn 2
  nlinarith only [this, Nat.mul_le_mul_left (l ^ 4) sl, Nat.mul_lt_mul_of_pos_right hi hi']

/-- If $p$ is polynomially bounded, so is `deletionBudget a (p a)`. -/
private lemma polyBounded_deletionBudget {p : ℕ → ℕ} (hp : PolyBounded p) :
    PolyBounded (fun a ↦ deletionBudget a (p a)) := by
  have b : PolyBounded (fun a ↦ spreadRadius a (p a)) := polyBounded_id.mul
    ((PowBounded.const two_le_addTwo 2).mul hp)
  have s : PolyBounded (fun a ↦ routeScale a (p a)) := PowBounded.add two_le_addTwo
    ((PowBounded.const two_le_addTwo 16).mul b)
    (PowBounded.const two_le_addTwo 4)
  have x := PowBounded.add two_le_addTwo ((PowBounded.const two_le_addTwo 2).mul b)
    (PowBounded.const two_le_addTwo 1)
  have v := (PowBounded.const two_le_addTwo 80).mul (s.pow 3)
  have a := (PowBounded.const two_le_addTwo 2).mul hp
  have l := a.mul (PowBounded.add two_le_addTwo v (PowBounded.const two_le_addTwo 1))
  have j := a.mul (PowBounded.add two_le_addTwo (PowBounded.add two_le_addTwo (l.mul x) v)
    (PowBounded.const two_le_addTwo 1))
  have i := a.mul (PowBounded.add two_le_addTwo (PowBounded.add two_le_addTwo
    (PowBounded.add two_le_addTwo (j.mul x) (l.mul x)) v)
    (PowBounded.const two_le_addTwo 1))
  exact PowBounded.add two_le_addTwo (PowBounded.add two_le_addTwo (PowBounded.add two_le_addTwo
    (i.mul x) (j.mul x)) (l.mul x)) v

/-- The number $2a^2$. -/
private def expansionFactor (a : ℕ) : ℕ := 2 * a ^ 2

/-- The value of `deletionBudget` at $a$ and $2a^2$. -/
private def deletionLimit (a : ℕ) : ℕ := deletionBudget a (expansionFactor a)

/-- The number $8a^2(2a^2 M + M + 1) + 3200a^4$, where $M$ is `deletionLimit a`. -/
private def pruningBound (a : ℕ) : ℕ :=
  8 * a ^ 2 * (2 * a ^ 2 * deletionLimit a + deletionLimit a + 1) + 3200 * a ^ 4

/-- The number $1600\,q^4$, where $q$ is the value of `logScale` at twice `pruningBound a`. -/
private def exceptionBound (a : ℕ) : ℕ := 1600 * (logScale (2 * pruningBound a)) ^ 4

/-- The function `deletionLimit` is polynomially bounded. -/
private lemma polyBounded_deletionLimit : PolyBounded deletionLimit :=
  polyBounded_deletionBudget (p := expansionFactor) ((PowBounded.const two_le_addTwo 2).mul
    (polyBounded_id.pow 2))

/-- The function `pruningBound` is polynomially bounded. -/
private lemma polyBounded_pruningBound : PolyBounded pruningBound := by
  have b := (PowBounded.const two_le_addTwo 2).mul (polyBounded_id.pow 2)
  exact PowBounded.add two_le_addTwo
    (((PowBounded.const two_le_addTwo 8).mul (polyBounded_id.pow 2)).mul
    (PowBounded.add two_le_addTwo (PowBounded.add two_le_addTwo
      (b.mul polyBounded_deletionLimit) polyBounded_deletionLimit)
      (PowBounded.const two_le_addTwo 1)))
    ((PowBounded.const two_le_addTwo 3200).mul (polyBounded_id.pow 4))

/-- The function `exceptionBound` is polylogarithmically bounded. -/
private lemma polylogBounded_exceptionBound : PolylogBounded exceptionBound :=
  (PowBounded.const two_le_logScale 1600).mul
  ((((PowBounded.const two_le_addTwo 2).mul polyBounded_pruningBound).logScale_comp).pow 4)

/-- For fixed $k$ the value of `sizeThreshold k` at `pruningBound a` and `exceptionBound a` is
quasipolynomially bounded in $a$. -/
private lemma quasipolyBounded_sizeThreshold (k : ℕ) :
    QuasipolyBounded (fun a ↦ sizeThreshold k (pruningBound a) (exceptionBound a)) := by
  have tc (n : ℕ) : QuasipolyBounded (fun _ ↦ n) := (PowBounded.const two_le_addTwo n).logScale_comp
  have x := polylogBounded_exceptionBound.mul (PowBounded.const two_le_logScale k)
  have u : QuasipolyBounded exceptionBound :=
    (polylogBounded_exceptionBound.trans polyBounded_logScale).logScale_comp
  have v : QuasipolyBounded pruningBound := polyBounded_pruningBound.logScale_comp
  have sd : QuasipolyBounded (fun a ↦ hittingBound k (pruningBound a) (exceptionBound a)) :=
    quasipolyBounded_mul (quasipolyBounded_mul (quasipolyBounded_add (quasipolyBounded_mul u (tc k))
      (tc 1))
      (quasipolyBounded_pow (quasipolyBounded_add v (tc 1)) x)) (quasipolyBounded_pow u
        (PowBounded.const two_le_logScale 3))
  have bd : QuasipolyBounded (fun a ↦ avoidBound k (pruningBound a) (exceptionBound a)) :=
    quasipolyBounded_add v (quasipolyBounded_mul (quasipolyBounded_add (quasipolyBounded_mul u sd)
      (quasipolyBounded_mul (quasipolyBounded_pow v
      (PowBounded.const two_le_logScale k)) (tc k)))
        (quasipolyBounded_pow (quasipolyBounded_add (quasipolyBounded_mul (tc 21) u)
        (tc 1)) polylogBounded_exceptionBound))
  exact quasipolyBounded_mul (tc 10) (quasipolyBounded_add bd
    (quasipolyBounded_mul (quasipolyBounded_pow bd (PowBounded.const two_le_logScale k)) (tc k)))

/-- For all $k$ and $r$ and all large $N$, with $a$ the value of `logScale` at $N$: $N < 2^a$, $k$
is less than the square of `routeScale a (expansionFactor a)`, twice `deletionLimit a` is less than
$N$, twice `pruningBound a` is at most $N$, $3(i^3 + i^2 c_i) \le 2N$ for all $i$ below
`exceptionBound a`, with $c_i$ the value of `boundaryCap` at $i$, and the value of `sizeThreshold r`
at `pruningBound a` and `exceptionBound a` is less than $N$. -/
private lemma eventually_thresholds (k r : ℕ) :
    ∀ᶠ N : ℕ in atTop, let a := logScale N
      N < 2 ^ a ∧ k < (routeScale a (expansionFactor a)) ^ 2 ∧ 2 * deletionLimit a < N ∧
        2 * pruningBound a ≤ N ∧
        (∀ i < exceptionBound a, 3 * (i ^ 3 + i ^ 2 * boundaryCap i) ≤ 2 * N) ∧
        sizeThreshold r (pruningBound a) (exceptionBound a) < N := by
  have aux : PolyBounded (fun a ↦ 3 * ((exceptionBound a) ^ 3 + (exceptionBound a) ^ 2 *
    (400 * exceptionBound a + 1))) := by
    have t := polylogBounded_exceptionBound.trans polyBounded_logScale
    exact (PowBounded.const two_le_addTwo 3).mul (PowBounded.add two_le_addTwo (t.pow 3)
      ((t.pow 2).mul
      (PowBounded.add two_le_addTwo ((PowBounded.const two_le_addTwo 400).mul t)
        (PowBounded.const two_le_addTwo 1))))
  have sm {f : ℕ → ℕ} (hf : PolyBounded f) : ∀ᶠ N in atTop, f (logScale N) < N :=
    hf.logScale_comp.eventually_lt_comp_logScale
  filter_upwards [sm ((PowBounded.const two_le_addTwo 2).mul polyBounded_deletionLimit), sm
    ((PowBounded.const two_le_addTwo 2).mul polyBounded_pruningBound),
    sm aux, (quasipolyBounded_sizeThreshold r).eventually_lt_comp_logScale,
      tendsto_logScale_atTop.eventually (eventually_gt_atTop k),
    eventually_ge_atTop 1] with N hl hs haux hn hk h1
  let a := logScale N
  have ha : k < a := hk
  have apos : 0 < a := by omega
  have hscale : a ≤ routeScale a (expansionFactor a) := by
    have h := Nat.le_mul_of_pos_right a (show 0 < 2 * expansionFactor a by
      unfold expansionFactor; positivity)
    unfold routeScale spreadRadius; omega
  refine ⟨(show N ≤ N ^ 2 by rw [sq]; exact Nat.le_mul_self _).trans_lt (sq_lt_two_pow_logScale N),
    ha.trans_le (hscale.trans (by rw [sq]; exact Nat.le_mul_self _)), hl, hs.le, ?_, hn⟩
  intro i hi
  have hsl : boundaryCap i ≤ 400 * exceptionBound a + 1 := Nat.add_le_add_right
    ((Nat.sqrt_le_self _).trans (Nat.mul_le_mul_left _ hi.le)) _
  exact (Nat.mul_le_mul_left 3 (Nat.add_le_add (Nat.pow_le_pow_left hi.le 3)
    (Nat.mul_le_mul (Nat.pow_le_pow_left hi.le 2) hsl))).trans (haux.le.trans (by omega))

/-- Four times `deletionLimit` at `logScale N` is less than $N$ for all large $N$. -/
private lemma eventually_four_mul_deletionLimit_lt :
    ∀ᶠ N in atTop, 4 * deletionLimit (logScale N) < N :=
  ((PowBounded.const two_le_addTwo 4).mul
    polyBounded_deletionLimit).logScale_comp.eventually_lt_comp_logScale

/-! ### Resiliently expanding sets -/

/-- Let $A$ and $B$ be subsets of a finite set with $n \ge 1600$ vertices each such that every
vertex of $A$ is adjacent to every vertex of $B$. Then $A \cup B$ has $2n$ vertices and is
resiliently expanding with every factor $j \ge 2$ under the deletion of $M \le n/2$ vertices. -/
private lemma resilientlyExpanding_of_biclique (hs : s.Finite) (ha : A ⊆ s) (hb : B ⊆ s)
    (hsize : A.ncard = n) (hsize' : B.ncard = n) (hadj : G.IsCompleteBetween A B)
    (hr : 1600 ≤ n) (hp : 2 ≤ j) (hm : 2 * M ≤ n) :
    (A ∪ B).ncard = 2 * n ∧ ResilientlyExpanding G (A ∪ B) j M := by
  have hd := hadj.disjoint
  have af := hs.subset ha
  have bf := hs.subset hb
  have hf := af.union bf
  have card : (A ∪ B).ncard = 2 * n := by rw [Set.ncard_union_eq hd af bf, hsize, hsize']; omega
  refine ⟨card, ?_⟩
  intro W hw hW
  let C := (A ∪ B) \ W
  have cf : C.Finite := hf.sdiff
  have hc : C.ncard + W.ncard = 2 * n := (Set.ncard_sdiff_add_ncard_of_subset hw hf).trans card
  have front (X : Set V) (hx : X ⊆ C) (hne : X.Nonempty) (hX : 2 * X.ncard ≤ (A ∪ B).ncard) :
      n ≤ 2 * (C ∩ G.externalNeighborSet X).ncard := by
    have ffin : (C ∩ G.externalNeighborSet X).Finite := cf.subset Set.inter_subset_left
    by_cases aa : ∃ x ∈ X, x ∈ A
    · obtain ⟨x, hxx, hxa⟩ := aa
      by_cases bb : ∃ y ∈ X, y ∈ B
      · obtain ⟨y, hyx, hyb⟩ := bb
        have sub : C \ X ⊆ C ∩ G.externalNeighborSet X := by
          rintro z hz
          refine ⟨hz.1, hz.2, ?_⟩
          rcases hz.1.1 with h | h
          · exact ⟨y, hyx, (hadj h hyb).symm⟩
          · exact ⟨x, hxx, hadj hxa h⟩
        have := Set.ncard_le_ncard sub ffin
        have := Set.ncard_sdiff_add_ncard_of_subset hx cf
        omega
      have sub : B ⊆ C ∩ G.externalNeighborSet X ∪ W := by
        intro z hz
        by_cases e : z ∈ W
        · exact .inr e
        exact .inl ⟨⟨.inr hz, e⟩, fun h ↦ bb ⟨z, h, hz⟩, x, hxx, hadj hxa hz⟩
      have := (Set.ncard_le_ncard sub (ffin.union (hf.subset hw))).trans (Set.ncard_union_le _ _)
      omega
    · obtain ⟨x, hxx⟩ := hne
      have hxb : x ∈ B := (hx hxx).1.resolve_left fun h ↦ aa ⟨_, hxx, h⟩
      have sub : A ⊆ C ∩ G.externalNeighborSet X ∪ W := by
        intro z hz
        by_cases e : z ∈ W
        · exact .inr e
        exact .inl ⟨⟨.inl hz, e⟩, fun h ↦ aa ⟨z, h, hz⟩, x, hxx, (hadj hz hxb).symm⟩
      have := (Set.ncard_le_ncard sub (ffin.union (hf.subset hw))).trans (Set.ncard_union_le _ _)
      omega
  refine ⟨C, Set.Subset.refl _, by omega, ?_, C, Set.Subset.refl _,
    Set.nonempty_of_ncard_ne_zero (by omega), ?_, ?_⟩
  · intro X hx hX
    rcases X.eq_empty_or_nonempty with rfl | hne
    · simp
    exact (show X.ncard ≤ n by omega).trans ((front X hx hne hX).trans
      (Nat.mul_le_mul_right _ hp))
  · intro y hy
    have hh := front {y} (Set.singleton_subset_iff.mpr hy) (Set.singleton_nonempty _)
      (by simp; omega)
    obtain ⟨⟨a, ha, b, hb, hn⟩, _⟩ := Set.one_lt_ncard_iff_nontrivial_and_finite.mp
      (show 1 < (C ∩ G.externalNeighborSet {y}).ncard by omega)
    obtain ⟨u, (rfl : u = y), hu⟩ := ha.2.2
    obtain ⟨v, (rfl : v = u), hv⟩ := hb.2.2
    exact ⟨a, ha.1, b, hb.1, hn, hu, hv⟩
  · intro y hy X hx hy' _ hX
    have hh := front X hx ⟨y, hy'⟩ hX
    have : X.ncard ≤ n := by omega
    nlinarith

/-- Let $s$ be minimal almost dense with parameter $n > 4(21j + k + 5)$ and without a biclique with
$k$ vertices on each side, where $k \le j$ and every $i \ge j$ is a large size. If $|s|$ satisfies
the last three inequalities of `eventually_thresholds`, for $N = |s|$ and $r = k$, then $s$ is
resiliently expanding with factor `expansionFactor a` under the deletion of `deletionLimit a`
vertices, where $a$ is the value of `logScale` at $|s|$. -/
private lemma MinimalAlmostDense.resilientlyExpanding (h : MinimalAlmostDense G s n)
    (box : NoBiclique G s k) (hK : k ≤ j) (hn : 4 * (21 * j + k + 5) < n)
    (had : ∀ i ≥ j, IsLargeSize i) (hs : 2 * pruningBound (logScale s.ncard) ≤ s.ncard)
    (hsmall : ∀ i < exceptionBound (logScale s.ncard), 3 * (i ^ 3 + i ^ 2 * boundaryCap i) ≤
      2 * s.ncard)
    (hb : sizeThreshold k (pruningBound (logScale s.ncard)) (exceptionBound (logScale s.ncard)) <
      s.ncard) :
    ResilientlyExpanding G s (expansionFactor (logScale s.ncard))
      (deletionLimit (logScale s.ncard)) := by
  intro W hw hW
  let a := logScale s.ncard
  obtain ⟨C, hc, hbig, hsz, exp, he⟩ := h.exists_expanding_subset hw hW a
    (logScale (2 * pruningBound a)) (pruningBound a)
    rfl rfl (Nat.le_add_right _ _) (Nat.le_add_left _ _) hs
  exact ⟨C, hc, hbig, exp, h.exists_stronglyExpanding_core box
    (hc.trans Set.sdiff_subset) hsz hK hn had hsmall he hb⟩

/-- For every $k$ there is $n$ such that every finite set $s$ whose induced graph is not
$n$-colourable has a subset $t$ that, for some subgraph $H$ of $G$ with a parity colouring and some
$m$ and $p > 0$, is resiliently expanding in $H$ with factor $p$ under the deletion of
`deletionBudget m p` vertices, where $k$ is less than the square of `routeScale m p`, $|t| < 2^m$
and $|t|$ is more than twice `deletionBudget m p`. -/
lemma exists_resilientlyExpanding (G : SimpleGraph V) (k : ℕ) :
    ∃ n : ℕ, ∀ s : Set V, s.Finite → ¬ (G.induce s).Colorable n →
      ∃ H ≤ G, ∃ f m p, ∃ t ⊆ s, IsParityColoring H f ∧ 0 < p ∧ k < (routeScale m p) ^ 2 ∧
        t.ncard < 2 ^ m ∧ 2 * deletionBudget m p < t.ncard ∧
          ResilientlyExpanding H t p (deletionBudget m p) := by
  obtain ⟨r, hr⟩ := eventually_atTop.1 ((eventually_thresholds k 1).and
    (eventually_four_mul_deletionLimit_lt.and (eventually_ge_atTop 1600)))
  let b := r + 1600
  have hb : 1600 ≤ b := by unfold b; omega
  obtain ⟨j, hj⟩ := eventually_atTop.1 (eventually_isLargeSize.and (eventually_ge_atTop b))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_thresholds k b)
  let d := 4 * (21 * j + b + 5) + 2 * N + 1
  have hd : 0 < d := by unfold d; omega
  refine ⟨2 * d, fun s hs hn ↦ ?_⟩
  obtain ⟨H, hle, f, t, ht, hf, htn, hden⟩ := exists_dense_bipartite_subgraph G hs hd hn
  have ht' : AlmostDense H t d := (Nat.mul_le_mul hden (Nat.sub_le _ _))
  obtain ⟨U, hu, h⟩ := AlmostDense.exists_minimal (hs.subset ht) htn ht' hd
  have sub := hu.trans ht
  by_cases box : NoBiclique H U b
  · have hsize : N ≤ U.ncard := by have := h.le_two_mul_ncard; unfold d at this; omega
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hN U.ncard hsize
    have hp : 0 < expansionFactor (logScale U.ncard) := by
      have := two_le_logScale U.ncard; unfold expansionFactor; positivity
    exact ⟨H, hle, f, logScale U.ncard, expansionFactor (logScale U.ncard), U, sub, hf, hp, h2, h1,
      h3,
      h.resilientlyExpanding box (hj j le_rfl).2 (by unfold d; omega)
        (fun i hi ↦ (hj i hi).1) h4 h5 h6⟩
  · unfold NoBiclique at box
    push Not at box
    obtain ⟨A, ha, B, hB, ca, cb, adj⟩ := box
    obtain ⟨⟨h1, h2, h3, _⟩, hl, _⟩ := hr (2 * b) (by unfold b; omega)
    have hp : 2 ≤ expansionFactor (logScale (2 * b)) := by
      have := two_le_logScale (2 * b); unfold expansionFactor; nlinarith
    obtain ⟨eq, he⟩ := resilientlyExpanding_of_biclique h.finite ha hB ca cb adj hb hp
      (show 2 * deletionLimit (logScale (2 * b)) ≤ b by omega)
    refine ⟨H, hle, f, logScale (2 * b), expansionFactor (logScale (2 * b)), A ∪ B,
      (Set.union_subset ha hB).trans sub,
      hf, by omega, h2, ?_, ?_, he⟩
    · rw [eq]; exact h1
    · rw [eq]; exact h3

end MathlibExt.GraphTheory.OddCycleLengths

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superpolynomial growth of the off-diagonal van der Waerden numbers

For every polynomial interval bound, we construct a colouring with no red three-term
progression and no blue progression of the prescribed length. We project base prime digits
linearly so that each long progression has many distinct images. Greedy selection meets
every such progression while excluding nonconstant triples of labels compatible with a carry.
Within one label, quotient parities remove the carries and a common sum of digit squares
forces the progression to be constant.


## Attribution
Source: AIM workshop Graph Ramsey theory, problem list, https://www.overleaf.com/read/mnvcscjjysvg,
Problem 43 (same text: AimPL, Graph Ramsey Theory, section 25, http://aimpl.org/graphramsey/1/).
UnsolvedMath record UM-20000965 (`AIM-COMBINATORICS-0090`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

namespace MathlibExt.Combinatorics.OffDiagonalVanDerWaerdenGrowthAIMCombinatoricsProblem90Wanted

@[expose] public section

/-- **Monochromatic arithmetic progression.** Let $c$ be a colouring of the natural numbers with
the two colours true and false, let $b$ be a colour and let $l, N$ be natural numbers. Then $c$
has a monochromatic progression of colour $b$ and length $l$ in $\{1, \dots, N\}$ when there are
natural numbers $a \ge 1$ and $d \ge 1$ with $a + (l - 1) d \le N$, where $l - 1$ is read as $0$
when $l = 0$, such that $c(a + j d) = b$ for every $j < l$. -/
def HasMonochromaticAP (c : ℕ → Bool) (b : Bool) (l N : ℕ) : Prop :=
  ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + (l - 1) * d ≤ N ∧ ∀ j < l, c (a + j * d) = b

/-- **Polynomial growth of the off-diagonal van der Waerden numbers (claim).** There are natural
numbers $C$ and $A$ such that for every $k \ge 1$, every colouring of the natural numbers in red
and blue has a red $3$-term or a blue $k$-term arithmetic progression $a, a + d, \dots$ with
$a \ge 1$, $d \ge 1$ and all terms in $\{1, \dots, C k^A\}$. Equivalently, the van der Waerden
number $W(3, k)$, the least $n$ such that every red/blue colouring of $\{1, \dots, n\}$ has a red
$3$-term or a blue $k$-term arithmetic progression, satisfies $W(3, k) \le C k^A$ for every
$k \ge 1$.

This is the AIM question (Graph Ramsey theory, Problem 43) stated as a claim. -/
def offDiagonalVanDerWaerdenPolynomial : Prop :=
  ∃ C A : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ c : ℕ → Bool,
    HasMonochromaticAP c true 3 (C * k ^ A) ∨ HasMonochromaticAP c false k (C * k ^ A)

end

open Finset

private def digit (p n i : ℕ) := n / p ^ i % p

private lemma digit_ext {p t x y : ℕ} (hx : x < p ^ t) (hy : y < p ^ t)
    (h : ∀ i < t, digit p x i = digit p y i) : x = y := by
  induction t generalizing x y with
  | zero => simp_all
  | succ t ih =>
    by_cases hp : p = 0
    · simp [hp] at hx
    have hx' : x / p < p ^ t :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hx)
    have hy' : y / p < p ^ t :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hy)
    have he := ih hx' hy' fun i hi ↦ by
      simpa [digit, Nat.div_div_eq_div_mul, pow_succ'] using h (i + 1) (by omega)
    have h0 := h 0 (by omega)
    simp only [digit, pow_zero, Nat.div_one] at h0
    calc
      x = _ := (Nat.mod_add_div x p).symm
      _ = y := by rw [h0, he, Nat.mod_add_div]

private def digits (p t n : ℕ) : Fin t → ZMod p := fun i ↦ (n / p ^ i.val : ℕ)

private lemma digits_inj {p t x y : ℕ} [NeZero p] (hx : x < p ^ t) (hy : y < p ^ t)
    (h : digits p t x = digits p t y) : x = y := by
  apply digit_ext hx hy
  intro i hi
  simpa [digits, digit, ZMod.val_natCast] using congrArg ZMod.val (congrFun h ⟨i, hi⟩)

private def parity (p t n : ℕ) : Fin t → Fin 2 :=
  fun i ↦ ⟨n / p ^ i.val % 2, Nat.mod_lt _ (by decide)⟩

private def energy (p t n : ℕ) := ∑ i : Fin t, digit p n i.val ^ 2

private lemma energy_le (p t n : ℕ) (hp : 0 < p) : energy p t n ≤ t * p ^ 2 := by
  unfold energy
  calc
    _ ≤ ∑ _ : Fin t, p ^ 2 := sum_le_sum fun i _ ↦
      Nat.pow_le_pow_left (Nat.mod_lt _ hp).le _
    _ = _ := by simp

private lemma quotient_bounds {q x y z : ℕ} (hq : 0 < q) (h : x + z = 2 * y) :
    x / q + z / q ≤ 2 * (y / q) + 1 ∧ 2 * (y / q) ≤ x / q + z / q + 1 := by
  have hx := Nat.mod_lt x hq
  have hy := Nat.mod_lt y hq
  have hz := Nat.mod_lt z hq
  have hsum : q * (x / q + z / q) + (x % q + z % q) =
      q * (2 * (y / q)) + 2 * (y % q) := by
    nlinarith [Nat.mod_add_div x q, Nat.mod_add_div y q, Nat.mod_add_div z q]
  constructor <;> by_contra! hn
  · have := Nat.mul_le_mul_left q (show 2 * (y / q) + 2 ≤ x / q + z / q by omega)
    rw [Nat.mul_add] at this
    omega
  · have := Nat.mul_le_mul_left q (show x / q + z / q + 2 ≤ 2 * (y / q) by omega)
    rw [Nat.mul_add] at this
    omega

private lemma equal_of_same_layer {p t x y z : ℕ} (hp : 0 < p)
    (hx : x < p ^ t) (hy : y < p ^ t) (hz : z < p ^ t) (h : x + z = 2 * y)
    (hpar : parity p t x = parity p t z)
    (hxy : energy p t x = energy p t y) (hzy : energy p t z = energy p t y) : x = y := by
  have hq (i : ℕ) (hi : i ≤ t) : x / p ^ i + z / p ^ i = 2 * (y / p ^ i) := by
    rcases hi.eq_or_lt with rfl | hi
    · simp [Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.div_eq_of_lt hz]
    have hb := quotient_bounds (pow_pos hp i) h
    have hpar' : (x / p ^ i) % 2 = (z / p ^ i) % 2 :=
      congrArg Fin.val (congrFun hpar ⟨i, hi⟩)
    omega
  have hd (i : Fin t) : digit p x i + digit p z i = 2 * digit p y i := by
    have expand (n : ℕ) : digit p n i + p * (n / p ^ (i.val + 1)) = n / p ^ i.val := by
      simpa [digit, pow_succ, Nat.div_div_eq_div_mul] using Nat.mod_add_div (n / p ^ i.val) p
    have hh := congrArg (p * ·) (hq (i.val + 1) i.isLt)
    nlinarith [expand x, expand y, expand z, hq i i.isLt.le]
  have hsq (i : Fin t) :
      ((digit p x i : ℤ) - digit p y i) ^ 2 + ((digit p z i : ℤ) - digit p y i) ^ 2 =
        (digit p x i : ℤ) ^ 2 + (digit p z i : ℤ) ^ 2 - 2 * (digit p y i : ℤ) ^ 2 := by
    have he : (digit p x i : ℤ) + digit p z i = 2 * digit p y i := by exact_mod_cast hd i
    nlinarith [congrArg (fun a : ℤ ↦ a * digit p y i) he]
  have hs := sum_congr (s₁ := (univ : Finset (Fin t))) rfl fun i _ ↦ hsq i
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hs
  have castEnergy (n : ℕ) : (∑ i : Fin t, (digit p n i : ℤ) ^ 2) = energy p t n := by
    simp [energy]
  simp only [castEnergy, hxy, hzy] at hs
  have hzero : ∑ i : Fin t, ((digit p x i : ℤ) - digit p y i) ^ 2 = 0 := by
    have hz' : 0 ≤ ∑ i : Fin t, ((digit p z i : ℤ) - digit p y i) ^ 2 := by positivity
    have hx' : 0 ≤ ∑ i : Fin t, ((digit p x i : ℤ) - digit p y i) ^ 2 := by positivity
    omega
  apply digit_ext hx hy
  intro i hi
  have he := (sum_sq_eq_zero_iff _ _).mp hzero ⟨i, hi⟩ (mem_univ _)
  exact_mod_cast sub_eq_zero.mp he

section Projection

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private noncomputable def samples (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (S : Finset V) (h : ℕ) : Finset (Fin h → V) := by
  classical
  exact (Fintype.piFinset fun _ ↦ S).filter (fun u ↦ LinearIndependent K u)

private lemma mem_samples {S : Finset V} {h : ℕ} {u : Fin h → V} :
    u ∈ samples K S h ↔ (∀ i, u i ∈ S) ∧ LinearIndependent K u := by
  classical
  simp [samples]

-- Each prefix of an independent tuple leaves at least `b` points outside its span.
private lemma samples_lower [Fintype K] [Finite V] {S : Finset V} {b h : ℕ}
    (hS : b + Fintype.card K ^ h ≤ S.card) : b ^ h ≤ (samples K S h).card := by
  classical
  let instFintypeV : Fintype V := Fintype.ofFinite V
  induction h with
  | zero =>
    have hm : (fun i : Fin 0 ↦ i.elim0 : Fin 0 → V) ∈ samples K S 0 :=
      mem_samples.mpr ⟨fun i ↦ i.elim0, linearIndependent_empty_type⟩
    simpa using card_pos.mpr ⟨_, hm⟩
  | succ h ih =>
    have hq : Fintype.card K ^ h ≤ Fintype.card K ^ (h + 1) :=
      Nat.pow_le_pow_right Fintype.card_pos (by omega)
    have ih' := ih (by omega)
    let T := samples K S h
    let U (u : Fin h → V) := S \ (Submodule.span K (Set.range u) : Set V).toFinset
    have hu (u) (hm : u ∈ T) : b ≤ (U u).card := by
      have hli := (mem_samples.mp hm).2
      have hc : (Submodule.span K (Set.range u) : Set V).toFinset.card = Fintype.card K ^ h := by
        rw [Set.toFinset_card]
        change Fintype.card (Submodule.span K (Set.range u)) = _
        rw [Module.card_eq_pow_finrank (K := K), finrank_span_eq_card hli]
        simp
      have := le_card_sdiff (Submodule.span K (Set.range u) : Set V).toFinset S
      dsimp [U]
      omega
    let addHead (z : (u : Fin h → V) × V) : Fin (h + 1) → V := Fin.cons z.2 z.1
    have hinj : Function.Injective addHead := by
      rintro ⟨u, a⟩ ⟨v, b'⟩ he
      obtain ⟨rfl, rfl⟩ := Fin.cons_injective2 he
      rfl
    have hsub : (T.sigma U).image addHead ⊆ samples K S (h + 1) := by
      intro f hf
      obtain ⟨⟨u, a⟩, hz, rfl⟩ := mem_image.mp hf
      obtain ⟨hum, ham⟩ := mem_sigma.mp hz
      obtain ⟨haS, ha⟩ := mem_sdiff.mp ham
      obtain ⟨hus, hli⟩ := mem_samples.mp hum
      exact mem_samples.mpr ⟨Fin.forall_fin_succ.mpr ⟨haS, hus⟩,
        hli.finCons (by simpa using ha)⟩
    calc
      b ^ (h + 1) ≤ T.card * b := by rw [pow_succ]; gcongr
      _ ≤ ∑ u ∈ T, (U u).card := by simpa using T.card_nsmul_le_sum _ _ hu
      _ = ((T.sigma U).image addHead).card := by rw [card_image_of_injective _ hinj, card_sigma]
      _ ≤ _ := card_le_card hsub

private lemma evaluation_surj {h : ℕ} (u : Fin h → V) (hu : LinearIndependent K u) :
    Function.Surjective (fun (f : V →ₗ[K] W) i ↦ f (u i)) := by
  classical
  intro z
  let a := Fintype.linearCombination K u
  have ha : a.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hu)
  refine ⟨(Fintype.linearCombination K z).comp a.leftInverse, funext fun i ↦ ?_⟩
  have hv : a (Pi.single i 1) = u i := by simp [a]
  have hl := a.leftInverse_apply_of_inj ha (Pi.single i 1)
  rw [hv] at hl
  simp [hl]

open scoped Classical in
private lemma evaluation_card [Fintype W] [DecidableEq W] {h : ℕ} (u : Fin h → V)
    (hu : LinearIndependent K u) (w : W) [Fintype (V →ₗ[K] W)] :
    (univ.filter (fun f : V →ₗ[K] W ↦ (fun i ↦ f (u i)) = fun _ ↦ w)).card *
        Fintype.card W ^ h = Fintype.card (V →ₗ[K] W) := by
  classical
  let e : (V →ₗ[K] W) →+ (Fin h → W) :=
    { toFun := fun f i ↦ f (u i), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have he : Function.Surjective e := evaluation_surj u hu
  have hf := Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective he (fun _ ↦ w))
  have hc := AddSubgroup.card_ker_mul_card_of_surjective he
  rw [← hf] at hc
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, e] using hc

-- A large fibre supplies many independent tuples, whereas only a fraction
-- `1 / |W|^h` of the maps take a given independent tuple to a prescribed value.
open scoped Classical in
private lemma projection_exists [Fintype K] [Finite V] [Fintype W] [DecidableEq W]
    {I : Type} [Fintype I] (S : I → Finset V) (b h k : ℕ) (hs : ∀ i, (S i).card ≤ k)
    (hsize : Fintype.card I * Fintype.card W * k ^ h <
      b ^ h * Fintype.card W ^ h) :
    ∃ f : V →ₗ[K] W, ∀ i w,
      ((S i).filter fun v ↦ f v = w).card < b + Fintype.card K ^ h := by
  classical
  let F := V →ₗ[K] W
  have instFiniteMaps : Finite F :=
    Finite.of_injective (fun (f : F) ↦ (f : V → W)) DFunLike.coe_injective
  let instFintypeMaps : Fintype F := Fintype.ofFinite _
  by_contra! hall
  choose idx val hv using hall
  let key (f : F) := (idx f, val f)
  have instNonemptyPair : Nonempty (I × W) := ⟨key 0⟩
  let count (j : I × W) := (univ.filter fun f : F ↦ key f = j).card
  obtain ⟨j, _, hmax⟩ := exists_max_image univ count univ_nonempty
  have hj : Fintype.card F ≤ Fintype.card (I × W) * count j := calc
    _ = ∑ z, count z := by
      simpa [count] using card_eq_sum_card_fiberwise (s := (univ : Finset F))
        (t := (univ : Finset (I × W))) (f := key) (fun _ _ ↦ mem_univ _)
    _ ≤ ∑ _ : I × W, count j := sum_le_sum fun i _ ↦ hmax i (mem_univ _)
    _ = _ := by simp
  let B := univ.filter fun f : F ↦ key f = j
  let T := samples K (S j.1) h
  let r (f : F) (u : Fin h → V) := (fun i ↦ f (u i)) = fun _ ↦ j.2
  have hl (f) (hf : f ∈ B) : b ^ h ≤ (T.bipartiteAbove r f).card := by
    have hj' := (mem_filter.mp hf).2
    have hb := hv f
    change b + Fintype.card K ^ h ≤ ((S (key f).1).filter fun x ↦ f x = (key f).2).card at hb
    rw [hj'] at hb
    apply (samples_lower hb).trans
    apply card_le_card
    intro u hu
    obtain ⟨hall', hli⟩ := mem_samples.mp hu
    exact mem_filter.mpr ⟨mem_samples.mpr ⟨fun i ↦ (mem_filter.mp (hall' i)).1, hli⟩,
      funext fun i ↦ (mem_filter.mp (hall' i)).2⟩
  let den := Fintype.card W ^ h
  have hd : 0 < den := pow_pos Fintype.card_pos _
  have hu (u) (hm : u ∈ T) : (B.bipartiteBelow r u).card ≤ Fintype.card F / den := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    apply le_trans _ (evaluation_card u (mem_samples.mp hm).2 j.2).le
    apply Nat.mul_le_mul_right
    exact card_le_card fun f hf ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩
  have hdbl := card_nsmul_le_card_nsmul r hl hu
  simp only [smul_eq_mul] at hdbl
  have ht : T.card ≤ k ^ h := by
    unfold T samples
    apply (card_filter_le ..).trans
    simpa using Nat.pow_le_pow_left (hs j.1) h
  have hbad : Fintype.card F ≤ (Fintype.card I * Fintype.card W) * B.card := by
    simpa [B, Fintype.card_prod, Fintype.card_subtype] using hj
  have hfinal := calc
    Fintype.card F * (b ^ h * den) ≤
        ((Fintype.card I * Fintype.card W) * B.card) * (b ^ h * den) :=
      Nat.mul_le_mul_right _ hbad
    _ = (Fintype.card I * Fintype.card W) * (B.card * b ^ h) * den := by ring
    _ ≤ (Fintype.card I * Fintype.card W) * (k ^ h * (Fintype.card F / den)) * den := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hdbl.trans (Nat.mul_le_mul_right _ ht)))
    _ = (Fintype.card I * Fintype.card W * k ^ h) * (Fintype.card F / den * den) := by ring
    _ ≤ (Fintype.card I * Fintype.card W * k ^ h) * Fintype.card F :=
      Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  rw [Nat.mul_comm (Fintype.card F)] at hfinal
  exact (Nat.not_le_of_lt hsize) (Nat.le_of_mul_le_mul_right hfinal Fintype.card_pos)

end Projection

section Covering

variable {I Q : Type} [Fintype I] [Fintype Q] [Nonempty Q]

private noncomputable def missed [DecidableEq Q] (S : I → Finset Q) (T : Finset Q) : Finset I := by
  classical
  exact univ.filter fun i ↦ Disjoint (S i) T

open scoped Classical in
private lemma cover_step [DecidableEq Q] (S : I → Finset Q) (T B : Finset Q) (m : ℕ)
    (hm : 0 < m) (hS : ∀ i, m ≤ (S i \ B).card) (hmiss : (missed S T).Nonempty) :
    ∃ x ∉ B, Fintype.card Q * (missed S (insert x T)).card + m * (missed S T).card ≤
      Fintype.card Q * (missed S T).card := by
  classical
  let U := missed S T
  let r (i : I) (x : Q) := x ∈ S i \ B
  let c (x : Q) := (U.bipartiteBelow r x).card
  obtain ⟨x, _, hmax⟩ := exists_max_image univ c univ_nonempty
  have hb := card_nsmul_le_card_nsmul r (s := U) (t := univ) (m := m) (n := c x)
    (fun i _ ↦ by
      have he : univ.bipartiteAbove r i = S i \ B := by ext x; simp [bipartiteAbove, r]
      rw [he]
      exact hS i) (fun y _ ↦ hmax y (mem_univ y))
  simp only [smul_eq_mul, card_univ] at hb
  have hpos : 0 < c x := by
    by_contra! h
    have := Nat.mul_pos (card_pos.mpr hmiss) hm
    change 0 < U.card * m at this
    rw [show c x = 0 by omega, Nat.mul_zero] at hb
    omega
  obtain ⟨i, hi⟩ := card_pos.mp hpos
  have hxB := (mem_sdiff.mp (mem_filter.mp hi).2).2
  refine ⟨x, hxB, ?_⟩
  have heq : missed S (insert x T) = U \ U.bipartiteBelow r x := by
    ext i
    simp [missed, U, r, hxB, disjoint_insert_right]
    tauto
  have hsub : U.bipartiteBelow r x ⊆ U := fun i hi ↦ (mem_filter.mp hi).1
  have hc := card_sdiff_add_card_eq_card hsub
  change (U \ U.bipartiteBelow r x).card + c x = U.card at hc
  rw [heq, Nat.mul_comm m]
  change _ + U.card * m ≤ Fintype.card Q * U.card
  calc
    _ ≤ _ + Fintype.card Q * c x := Nat.add_le_add_left hb _
    _ = _ := by rw [← Nat.mul_add, hc]

-- Within each block of `a` selections, the number of unhit sets drops by a factor of `p`.
open scoped Classical in
private lemma covering [DecidableEq Q] (S : I → Finset Q) (good : Finset Q → Prop)
    (forbid : Finset Q → Finset Q) (m a p rounds : ℕ)
    (hempty : good ∅) (hadd : ∀ T, good T → ∀ x ∉ forbid T, good (insert x T))
    (hroom : ∀ T, T.card < a * rounds → ∀ i, m ≤ (S i \ forbid T).card)
    (hm : 0 < m) (ha : Fintype.card Q * p ≤ a * m)
    (hn : Fintype.card I < p ^ rounds) :
    ∃ T, good T ∧ ∀ i, ∃ x ∈ S i, x ∈ T := by
  classical
  let cap := Fintype.card Q
  let size (T) := (missed S T).card
  have steps (T) (hg : good T) (j : ℕ) (hc : T.card + j ≤ a * rounds) :
      ∃ U, good U ∧ U.card ≤ T.card + j ∧
        cap * size U + j * m * size U ≤ cap * size T := by
    induction j with
    | zero => exact ⟨T, hg, by omega, by simp⟩
    | succ j ih =>
      obtain ⟨U, hug, hu, hpot⟩ := ih (by omega)
      by_cases hzero : size U = 0
      · exact ⟨U, hug, by omega, by simp [hzero]⟩
      obtain ⟨x, hx, hd⟩ := cover_step S U (forbid U) m hm (hroom U (by omega))
        (card_pos.mp (Nat.pos_of_ne_zero hzero))
      let U' := insert x U
      change cap * size U' + m * size U ≤ cap * size U at hd
      have hle : size U' ≤ size U := Nat.le_of_mul_le_mul_left (by omega : cap * size U' ≤ _)
        (by dsimp [cap]; exact Fintype.card_pos)
      have h₁ := Nat.mul_le_mul_left (j * m) hle
      have h₂ := Nat.mul_le_mul_left m hle
      refine ⟨U', hadd U hug x hx, (card_insert_le ..).trans (by omega), ?_⟩
      rw [Nat.succ_mul, Nat.add_mul]
      omega
  have blocks (j : ℕ) (hj : j ≤ rounds) :
      ∃ T, good T ∧ T.card ≤ a * j ∧ p ^ j * size T ≤ Fintype.card I := by
    induction j with
    | zero => exact ⟨∅, hempty, by simp, by simpa using (missed S ∅).card_le_univ⟩
    | succ j ih =>
      obtain ⟨T, hg, hc, hcount⟩ := ih (by omega)
      have hh : T.card + a ≤ a * rounds := calc
        _ ≤ a * j + a := by omega
        _ = a * (j + 1) := (Nat.mul_succ ..).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hj
      obtain ⟨U, hU, hu, hh'⟩ := steps T hg a hh
      have hmul := Nat.mul_le_mul_right (size U) ha
      change cap * p * size U ≤ _ at hmul
      rw [Nat.mul_assoc] at hmul
      have hpU : p * size U ≤ size T := Nat.le_of_mul_le_mul_left
        (by omega : cap * (p * size U) ≤ cap * size T) (by dsimp [cap]; exact Fintype.card_pos)
      refine ⟨U, hU, by rw [Nat.mul_succ]; omega, ?_⟩
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hpU).trans hcount
  obtain ⟨T, hg, _, ht⟩ := blocks rounds le_rfl
  have hzero : size T = 0 := by
    by_contra! h
    have h' := Nat.mul_le_mul_left (p ^ rounds) (Nat.one_le_iff_ne_zero.mpr h)
    omega
  refine ⟨T, hg, fun i ↦ ?_⟩
  by_contra! h
  have hi : i ∈ missed S T := mem_filter.mpr ⟨mem_univ _, disjoint_left.mpr h⟩
  exact (Nat.ne_of_gt (card_pos.mpr ⟨i, hi⟩)) hzero

end Covering

section Separation

variable {W P : Type} [AddCommGroup W] [Fintype P]

private def separated (E : Finset W) (T : Finset (W × P)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a.1 + c.1 - (b.1 + b.1) ∈ E → a = b ∧ c = b

private noncomputable def locations [DecidableEq W] (half : W → W) (u v e : W) : Finset W := by
  classical
  exact {e + (u + u) - v, half (u + v - e), half (e + (u + u)), u - e}

private noncomputable def forbidden [DecidableEq W] (half : W → W) (E : Finset W)
    (T : Finset (W × P)) : Finset (W × P) := by
  classical
  exact (((T ×ˢ T) ×ˢ E).biUnion fun z ↦ locations half z.1.1.1 z.1.2.1 z.2) ×ˢ univ

private lemma forbidden_card [DecidableEq W] (half : W → W) (E : Finset W) (T : Finset (W × P)) :
    (forbidden half E T).card ≤ T.card * T.card * E.card * 4 * Fintype.card P := by
  classical
  unfold forbidden
  rw [card_product, card_univ]
  apply Nat.mul_le_mul_right
  apply (card_biUnion_le_card_mul _ _ 4 fun _ _ ↦ ?_).trans_eq
  · simp
  · unfold locations
    calc
      _ ≤ _ + 1 := card_insert_le ..
      _ ≤ (_ + 1) + 1 := Nat.add_le_add_right (card_insert_le ..) _
      _ ≤ ((_ + 1) + 1) + 1 := Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le ..) _) _
      _ = _ := by simp

open scoped Classical in
private lemma separated_insert [DecidableEq W] [DecidableEq P] (half : W → W)
    (hh : ∀ w, half (w + w) = w)
    (E : Finset W) {T : Finset (W × P)} (hT : separated E T) {x : W × P}
    (hx : x ∉ forbidden half E T) : separated E (insert x T) := by
  classical
  have bad {u v : W × P} (hu : u ∈ T) (hv : v ∈ T) {e : W} (he : e ∈ E)
      (hc : x.1 ∈ locations half u.1 v.1 e) : False :=
    hx (mem_product.mpr ⟨mem_biUnion.mpr ⟨((u, v), e),
      mem_product.mpr ⟨mem_product.mpr ⟨hu, hv⟩, he⟩, hc⟩, mem_univ _⟩)
  intro a ha b hb c hc he
  simp only [mem_insert] at ha hb hc
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  all_goals try subst a
  all_goals try subst b
  all_goals try subst c
  · exact ⟨rfl, rfl⟩
  · exact (bad hc hc he (by simp [locations])).elim
  · exact (bad hb hb he (by simp [locations, show
      x.1 + x.1 - (b.1 + b.1) + (b.1 + b.1) = x.1 + x.1 by abel, hh])).elim
  · exact (bad hb hc he (by simp [locations])).elim
  · exact (bad ha ha he (by simp [locations])).elim
  · exact (bad ha hc he (by simp [locations, show
      a.1 + c.1 - (a.1 + c.1 - (x.1 + x.1)) = x.1 + x.1 by abel, hh])).elim
  · exact (bad hb ha he (by simp [locations])).elim
  · exact hT a ha b hb c hc he

end Separation

private def carries (p t : ℕ) [NeZero p] : Finset (Fin t → ZMod p) :=
  Fintype.piFinset fun _ ↦ {-1, 0, 1}

private lemma carries_card (p t : ℕ) [NeZero p] : (carries p t).card ≤ 3 ^ t := by
  have hc : ({-1, 0, 1} : Finset (ZMod p)).card ≤ 3 := calc
    _ ≤ _ + 1 := card_insert_le ..
    _ ≤ (_ + 1) + 1 := Nat.add_le_add_right (card_insert_le ..) _
    _ = _ := by simp
  simpa [carries] using Nat.pow_le_pow_left hc t

private lemma carry_mem {p t x y z : ℕ} [NeZero p] (h : x + z = 2 * y) :
    digits p t x + digits p t z - (digits p t y + digits p t y) ∈ carries p t := by
  apply Fintype.mem_piFinset.mpr
  intro i
  let q := p ^ i.val
  have hb := quotient_bounds (q := q) (pow_pos (NeZero.pos p) _) h
  have hcases : x / q + z / q + 1 = y / q + y / q ∨ x / q + z / q = y / q + y / q ∨
      x / q + z / q = y / q + y / q + 1 := by omega
  change (x / q : ℕ) + (z / q : ℕ) - ((y / q : ℕ) + (y / q : ℕ) : ZMod p) ∈ _
  simp only [mem_insert, mem_singleton]
  rcases hcases with hh | hh | hh
  · left
    have he := congrArg (fun n : ℕ ↦ (n : ZMod p)) hh
    push_cast at he
    rw [← he]
    abel
  · right; left
    have he := congrArg (fun n : ℕ ↦ (n : ZMod p)) hh
    push_cast at he
    rw [he, sub_self]
  · right; right
    have he := congrArg (fun n : ℕ ↦ (n : ZMod p)) hh
    push_cast at he
    rw [he]
    abel

open scoped Classical in
private lemma image_lower {V W : Type} [DecidableEq W] (S : Finset V) (f : V → W) {a b : ℕ}
    (hcard : a * b ≤ S.card) (hb : 0 < b) (hf : ∀ w, (S.filter fun v ↦ f v = w).card ≤ b) :
    a ≤ (S.image f).card := by
  classical
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    _ ≤ S.card := hcard
    _ = _ := card_eq_sum_card_image f S
    _ ≤ ∑ _ ∈ S.image f, b := sum_le_sum fun w _ ↦ hf w
    _ = _ := by simp

set_option maxRecDepth 8192 in
private lemma counterexample (C A : ℕ) :
    ∃ k ≥ 1, ∃ c : ℕ → Bool,
      ¬ HasMonochromaticAP c true 3 (C * k ^ A) ∧ ¬ HasMonochromaticAP c false k (C * k ^ A) := by
  classical
  let r := A + 4
  let D := 48 * r
  let L := 192 * r + 1
  let t := L * (A + 1)
  let threshold := max (max (C + 1) 5) (max (2 * t + 1) (max (3 ^ t) (2 ^ t * (t + 1))))
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes threshold
  simp only [threshold, max_le_iff] at hp
  obtain ⟨⟨hC, h5⟩, hround, hcarry, hpalette⟩ := hp
  have instPrime : Fact p.Prime := ⟨hprime⟩
  have hp₂ : 2 < p := by omega
  have hp₁ : 0 < p := by omega
  let k := p ^ L
  let V := Fin t → ZMod p
  let W := Fin D → ZMod p
  let P := (Fin t → Fin 2) × Fin (t * p ^ 2 + 1)
  let I := {z : Fin (p ^ t) × Fin (p ^ t) //
    0 < z.2.val ∧ z.1.val + (k - 1) * z.2.val < p ^ t}
  let point (i : I) (j : Fin k) := i.1.1.val + j.val * i.1.2.val
  have hpoint (i : I) (j : Fin k) : point i j < p ^ t := by
    apply lt_of_le_of_lt _ i.2.2
    apply Nat.add_le_add_left
    exact Nat.mul_le_mul_right _ (by omega : j.val ≤ k - 1)
  let S (i : I) : Finset V := univ.image fun j ↦ digits p t (point i j)
  have hS (i : I) : (S i).card = k := by
    have hinj : Function.Injective (fun j ↦ digits p t (point i j)) := by
      intro j j' he
      have hh := digits_inj (hpoint i j) (hpoint i j') he
      apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_right i.2.1 (Nat.add_left_cancel hh)
    simp [S, card_image_of_injective _ hinj]
  have hI : Fintype.card I ≤ p ^ (2 * t) := calc
    _ ≤ Fintype.card (Fin (p ^ t) × Fin (p ^ t)) := Fintype.card_subtype_le _
    _ = _ := by simp [two_mul, pow_add]
  have hW : Fintype.card W = p ^ D := by simp [W]
  -- The fibre bound below leaves at least p^(40r) different labels in each progression.
  let b := p ^ (152 * r)
  let h := 96 * r
  have hsizes : Fintype.card I * Fintype.card W * k ^ h < b ^ h * Fintype.card W ^ h := by
    rw [hW]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right (k ^ h) (Nat.mul_le_mul_right _ hI))
    dsimp [k, b]
    simp only [← pow_mul, ← pow_add]
    apply Nat.pow_lt_pow_right (by omega)
    dsimp [D, h, t, L, r]
    nlinarith [Nat.zero_le (A ^ 2)]
  obtain ⟨f, hf⟩ := projection_exists (K := ZMod p) (W := W) S b h k
    (fun i ↦ (hS i).le) hsizes
  let fine (n : ℕ) : P := (parity p t n, ⟨energy p t n, by have := energy_le p t n hp₁; omega⟩)
  let label (n : ℕ) : W × P := (f (digits p t n), fine n)
  let sets (i : I) := univ.image fun j ↦ label (point i j)
  have hsets (i : I) : p ^ (40 * r) ≤ (sets i).card := by
    have hf' (w : W) : ((S i).filter fun v ↦ f v = w).card ≤ p ^ (152 * r + 1) := by
      have hle := (hf i w).le
      rw [ZMod.card] at hle
      have hhb : p ^ h ≤ b := Nat.pow_le_pow_right hp₁ (by dsimp [h]; omega)
      have hbt : b * 2 ≤ b * p := Nat.mul_le_mul_left _ (by omega)
      rw [pow_succ]
      change _ ≤ b * p
      exact hle.trans (by rw [Nat.mul_two] at hbt; omega)
    have hexp : 40 * r + (152 * r + 1) = L := by dsimp [L]; omega
    have hmulk : p ^ (40 * r) * p ^ (152 * r + 1) = k := by rw [← pow_add, hexp]
    have him := image_lower (S i) f (a := p ^ (40 * r))
      (b := p ^ (152 * r + 1)) (by rw [hmulk, hS])
      (pow_pos hp₁ _) hf'
    have heq : (S i).image f = (sets i).image Prod.fst := by
      simp only [S, sets, image_image]
      rfl
    rw [heq] at him
    exact him.trans card_image_le
  let E := (carries p t).image f
  have hE : E.card ≤ p := card_image_le.trans ((carries_card p t).trans (by omega))
  let half (w : W) : W := fun i ↦ w i / 2
  have hh (w : W) : half (w + w) = w := by
    have htwo : (2 : ZMod p) ≠ 0 := by
      exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by decide) hp₂)
    funext i
    apply (div_eq_iff htwo).mpr
    change w i + w i = w i * 2
    ring
  have hP : Fintype.card P ≤ p ^ 4 := by
    change Fintype.card ((Fin t → Fin 2) × Fin (t * p ^ 2 + 1)) ≤ _
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have h₁ : 2 ^ t * (t + 1) ≤ p := by omega
    have h₂ : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp₁
    calc
      _ ≤ 2 ^ t * ((t + 1) * p ^ 2) := Nat.mul_le_mul_left _ (by rw [Nat.add_mul]; omega)
      _ ≤ p * p ^ 2 := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h₁
      _ ≤ _ := by rw [show p * p ^ 2 = p ^ 3 by ring]; exact Nat.pow_le_pow_right hp₁ (by decide)
  -- Even at the last selection, the forbidden labels occupy at most half of each image.
  let m := p ^ (39 * r)
  let a := p ^ (9 * r + 6)
  let rounds := 2 * t + 1
  have hroom (T : Finset (W × P)) (hc : T.card < a * rounds) (i : I) :
      m ≤ (sets i \ forbidden half E T).card := by
    have hT : T.card ≤ p ^ (9 * r + 7) := calc
      _ ≤ a * rounds := hc.le
      _ ≤ a * p := Nat.mul_le_mul_left _ (by dsimp [rounds]; omega)
      _ = _ := (pow_succ ..).symm
    have hbnd := (forbidden_card half E T).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hT hT) hE)
        (by omega : 4 ≤ p)) hP)
    have hpow : (forbidden half E T).card ≤ m := by
      apply hbnd.trans
      change p ^ (9 * r + 7) * p ^ (9 * r + 7) * p * p * p ^ 4 ≤ p ^ (39 * r)
      rw [← pow_add, ← pow_succ, ← pow_succ, ← pow_add]
      apply Nat.pow_le_pow_right hp₁
      dsimp [r]
      omega
    have hm : m * 2 ≤ p ^ (40 * r) := calc
      _ ≤ m * p := Nat.mul_le_mul_left _ (by omega)
      _ = p ^ (39 * r + 1) := (pow_succ ..).symm
      _ ≤ _ := Nat.pow_le_pow_right hp₁ (by dsimp [r]; omega)
    have := hsets i
    have := card_le_card_sdiff_add_card (s := sets i) (t := forbidden half E T)
    omega
  have ha : Fintype.card (W × P) * p ≤ a * m := by
    rw [Fintype.card_prod, hW]
    apply (Nat.mul_le_mul_right p (Nat.mul_le_mul_left _ hP)).trans
    change p ^ D * p ^ 4 * p ≤ p ^ (9 * r + 6) * p ^ (39 * r)
    rw [← pow_add, ← pow_succ, ← pow_add]
    exact Nat.pow_le_pow_right hp₁ (by dsimp [D]; omega)
  have hr : Fintype.card I < p ^ rounds :=
    hI.trans_lt (Nat.pow_lt_pow_right (by omega) (by dsimp [rounds]; omega))
  obtain ⟨T, hsep, hhit⟩ := covering sets (separated E) (forbidden half E) m a p rounds
    (by simp [separated]) (fun _ hg _ hx ↦ separated_insert half hh E hg hx)
    hroom (pow_pos hp₁ _) ha hr
  let c (n : ℕ) := decide (label n ∈ T)
  have hpk : p ≤ k := by
    simpa using (Nat.pow_le_pow_right hp₁ (show 1 ≤ L by dsimp [L]; omega))
  have hk : 2 ≤ k := by omega
  have hN : C * k ^ A < p ^ t := calc
    _ < k * k ^ A := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    _ = p ^ t := by rw [Nat.mul_comm, ← pow_succ, ← pow_mul]
  refine ⟨k, by omega, c, ?_, ?_⟩
  · rintro ⟨u, d, _, hd, hend, hmono⟩
    have hm (j : ℕ) (hj : j < 3) : label (u + j * d) ∈ T := of_decide_eq_true (hmono j hj)
    have hx : label u ∈ T := by simpa using hm 0 (by decide)
    have hy : label (u + d) ∈ T := by simpa using hm 1 (by decide)
    have hz := hm 2 (by decide)
    have hrel : u + (u + 2 * d) = 2 * (u + d) := by omega
    have he : (label u).1 + (label (u + 2 * d)).1 -
        ((label (u + d)).1 + (label (u + d)).1) ∈ E := by
      apply mem_image.mpr
      refine ⟨_, carry_mem (p := p) (t := t) hrel, ?_⟩
      simp [label]
    obtain ⟨hxy, hzy⟩ := hsep _ hx _ hy _ hz he
    have hmax : u + 2 * d < p ^ t := lt_of_le_of_lt hend hN
    have eqn := equal_of_same_layer hp₁ (by omega : u < p ^ t) (by omega) hmax hrel
      (congrArg (fun q : W × P ↦ q.2.1) (hxy.trans hzy.symm))
      (congrArg (fun q : W × P ↦ q.2.2.val) hxy)
      (congrArg (fun q : W × P ↦ q.2.2.val) hzy)
    omega
  · rintro ⟨u, d, _, hd, hend, hmono⟩
    have hlast := hend.trans_lt hN
    have hd' : d ≤ (k - 1) * d := by simpa using Nat.mul_le_mul_right d (by omega : 1 ≤ k - 1)
    let i : I := ⟨(⟨u, by omega⟩, ⟨d, by omega⟩), hd, hlast⟩
    obtain ⟨v, hv, hvT⟩ := hhit i
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    have hf' : c (point i j) = false := hmono j.val j.isLt
    exact (of_decide_eq_false hf') hvT

/-- **The off-diagonal van der Waerden numbers are not polynomially bounded.** There are no
natural numbers $C$ and $A$ such that for every $k \ge 1$, every colouring of the natural numbers
in red and blue has a red $3$-term or a blue $k$-term arithmetic progression $a, a + d, \dots$
with $a \ge 1$, $d \ge 1$ and all terms in $\{1, \dots, C k^A\}$.

Equivalently, the van der Waerden number $W(3, k)$, the least $n$ such that every red/blue
colouring of $\{1, \dots, n\}$ has a red $3$-term or a blue $k$-term arithmetic progression, is
not bounded by $C k^A$ for any constants $C$ and $A$. Green proved that for some constant $c > 0$
and all sufficiently large $k$, $W(3, k) \ge k^{b(k)}$ with
$b(k) = c (\log k / \log \log k)^{1/3}$, which tends to infinity (the colours of his colouring are
swapped relative to this statement, which is symmetric).

Source: AIM workshop Graph Ramsey theory,
problem list, https://www.overleaf.com/read/mnvcscjjysvg, Problem 43 (same text: AimPL, Graph Ramsey
Theory, section 25, http://aimpl.org/graphramsey/1/); resolution: B. Green, New lower bounds for van
der Waerden numbers, Forum Math. Pi 10 (2022), e18, arXiv:2102.01543, abstract and main theorem:
there is a red-blue colouring of [N] with no blue 3-term progression and no red progression of
length e^{C (log N)^{3/4} (log log N)^{1/4}}, so w(3, k) ≥ k^{b(k)} with b(k) = c (log k / log log
k)^{1/3} → ∞; Z. Hunter (arXiv:2111.01099) improved this to w(3, k) ≥ k^{c log k / log log k},
https://doi.org/10.1017/fmp.2022.12.
-/
public theorem offDiagonalVanDerWaerdenPolynomial_refuted :
    ¬ offDiagonalVanDerWaerdenPolynomial
    := by
  rintro ⟨C, A, h⟩
  obtain ⟨k, hk, c, hred, hblue⟩ := counterexample C A
  exact (h k hk c).elim hred hblue

end MathlibExt.Combinatorics.OffDiagonalVanDerWaerdenGrowthAIMCombinatoricsProblem90Wanted

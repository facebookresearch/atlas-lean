/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.Basis
public import MathlibExt.Combinatorics.Additive.Sidon
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Sidon sets that are asymptotic bases of order three (Erdős Problem 157)

We encode primes by the exponents of their residues at a sequence of auxiliary primes.
At each level, many sums of three exponent vectors have large fibers, and a small family
of translates of these sums covers the whole group. In each fiber the triples use disjoint
labels. This lets us choose one encoding per label while hitting every required integer.
Additional digits distinguish the translates in sums of two without restricting sums of three.

The prime labels at level `k` are at most `2 ^ (21000 * k ^ 2)`, whereas the product
of the first `k` auxiliary primes lies between `2 ^ (60000 * k ^ 2)` and
`2 ^ (60000 * k ^ 2 + k)`. Thus the modulus separates pair products but leaves exponential
multiplicity for triples. For a pair from levels `k ≥ l`, we recover the larger prime
from the final blocks if `5 * l ^ 2 ≤ 3 * k ^ 2`. Otherwise the first `l` blocks already
recover the product of both primes. This is why the comparison works across levels.

Source: T. F. Bloom, Erdős Problems, Problem #157, https://www.erdosproblems.com/157 (status
PROVED). UnsolvedMath record UM-30006744 (`EP-157`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Sidon sets are the repository's `Set.IsSidon` (all sums `a + b`, `a ≤ b`, distinct) and asymptotic
bases `Set.IsAsymptoticAddBasisOfOrder 3`. Compared with the formal-conjectures statement
`ErdosProblems/157.lean` (equivalent; no code imported).
-/

namespace MathlibExt.NumberTheory.SidonAsymptoticBasisErdosProblem157Wanted

/-- Erdős Problem 157: some infinite Sidon set `A ⊆ ℕ` is an asymptotic additive basis of order
`3` (every sufficiently large integer is the sum of three elements of `A`). -/
@[expose] public def sidonAsymptoticBasisOfOrderThree : Prop :=
  ∃ A : Set ℕ, A.Infinite ∧ A.IsSidon ∧ A.IsAsymptoticAddBasisOfOrder 3

open Finset Filter
open Fintype (card)

noncomputable section

/-! ## Simultaneous finite choice

We use the same estimate to cover a group by translates and to choose the encodings.
A batch of `l` independent trials misses at most half the time. -/

private lemma half_bound {m g l : ℕ} (hp : 0 < m + g) (h : m + g ≤ l * g) :
    2 * m ^ l ≤ (m + g) ^ l := by
  have aux (n : ℕ) : m ^ n * (m + n * g) ≤ (m + g) ^ n * m := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      calc
        _ ≤ m ^ n * (m + n * g) * (m + g) := by
          nlinarith only [Nat.zero_le (m ^ n * n * g ^ 2)]
        _ ≤ _ := by simpa only [mul_right_comm _ m (m + g)] using Nat.mul_le_mul_right (m + g) ih
  by_cases hm : m = 0
  · cases l with
    | zero => simp only [zero_mul] at h; omega
    | succ l => simp [hm]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hm)
  calc
    _ = m ^ l * (m + m) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (show m + m ≤ m + l * g by omega)).trans (aux l)

private lemma hit {A I J X Y : Type} [Fintype A] [Fintype I] [Fintype J] [Finite X]
    [Fintype Y] [Nonempty Y] [DecidableEq I] (l e : ℕ) (targets : card A < 2 ^ e)
    (trials : card J = l * e)
    (slot : A → J × I → X) (disjoint : ∀ a, Function.Injective (slot a))
    (good : A → J → Finset (I → Y)) (g : ℕ) (size : ∀ a j, #(good a j) = g)
    (le : g ≤ card (I → Y)) (many : card (I → Y) ≤ l * g) :
    ∃ f : X → Y, ∀ a, ∃ j, (fun i => f (slot a (j, i))) ∈ good a j := by
  classical
  let : Fintype X := Fintype.ofFinite _
  let bad (a : A) := univ.filter fun f : X → Y => ∀ j, (fun i => f (slot a (j, i))) ∉ good a j
  have bound (a : A) : 2 ^ e * #(bad a) ≤ card (X → Y) := by
    let P := Set.range (slot a)
    let split := Equiv.piEquivPiSubtypeProd (· ∈ P) (fun _ => Y)
    let pack : (X → Y) ≃ (J → I → Y) × ({x // x ∉ P} → Y) :=
      split.trans (Equiv.prodCongr
        ((Equiv.arrowCongr (Equiv.ofInjective _ (disjoint a)).symm (Equiv.refl Y)).trans
          (Equiv.curry J I Y)) (Equiv.refl _))
    have hc : #(bad a) ≤ #(Fintype.piFinset fun j : J => (good a j)ᶜ) *
        card ({x // x ∉ P} → Y) := by
      rw [← card_univ, ← card_product]
      refine card_le_card_of_injOn pack ?_ pack.injective.injOn
      intro f hf
      exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
        mem_compl.mpr ((mem_filter.mp hf).2 j), mem_univ _⟩
    simp only [Fintype.card_piFinset, card_compl, size, prod_const, card_univ] at hc
    refine (Nat.mul_le_mul_left _ hc).trans ?_
    rw [Fintype.card_congr pack, Fintype.card_prod, Fintype.card_fun (α := J), trials,
      ← mul_assoc, pow_mul, pow_mul, ← mul_pow]
    have hh := half_bound (m := card (I → Y) - g) (g := g)
      (l := l) (by rw [Nat.sub_add_cancel le]; exact Fintype.card_pos)
      (by rw [Nat.sub_add_cancel le]; exact many)
    rw [Nat.sub_add_cancel le] at hh
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)
  have h : #(univ.biUnion bad) < #(univ : Finset (X → Y)) := by
    apply lt_of_mul_lt_mul_left' (a := 2 ^ e)
    calc
      _ ≤ 2 ^ e * ∑ a, #(bad a) := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _a : A, card (X → Y) := by rw [Finset.mul_sum]; exact sum_le_sum fun a _ => bound a
      _ < _ := by
        simp only [sum_const, card_univ, smul_eq_mul]
        exact Nat.mul_lt_mul_of_pos_right targets Fintype.card_pos
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨f, fun a => by
    by_contra! hn
    exact hf (mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨mem_univ _, hn⟩⟩)⟩

/-! ## Scales and prime labels

All cardinality estimates except the supply of primes will be inequalities of natural
numbers. We use generous constants to pay for the tags and the variable terminal part. -/

private structure Large (k : ℕ) : Prop where
  big : 2000 ≤ k
  exp : 1000000 * k ^ 2 < 2 ^ k

private lemma eventually_large : ∀ᶠ k in atTop, Large k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1 : ℝ) < 2 by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 1000000 by norm_num))
  filter_upwards [eventually_ge_atTop 2000, h] with k hk he
  refine ⟨hk, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm] at he
  exact_mod_cast he

private def P (k : ℕ) := 2 ^ (21000 * k ^ 2)
private def count (k : ℕ) := 2 ^ (21000 * k ^ 2 - k)
private abbrev Label (k : ℕ) := Fin 3 × Fin (count k)
private abbrev Shift (k : ℕ) := Fin (2 ^ (5 * k))
private abbrev Trial (k : ℕ) := Fin (2 ^ (1800 * k ^ 2 + k))

private lemma count_mul (k : ℕ) : count k * 2 ^ k = P k := by
  rw [count, P, ← pow_add, Nat.sub_add_cancel
    (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) k])]

private lemma aux_exists (i : ℕ) : ∃ p : ℕ, p.Prime ∧ 2 ^ (60000 * (2 * i + 1)) < p ∧
    p ≤ 2 ^ (60000 * (2 * i + 1) + 1) := by
  rw [pow_succ, mul_comm _ 2]
  exact Nat.exists_prime_lt_and_le_two_mul _ (by positivity)

private def q (i : ℕ) := (aux_exists i).choose
private lemma q_spec (i : ℕ) : (q i).Prime ∧ 2 ^ (60000 * (2 * i + 1)) < q i ∧
    q i ≤ 2 ^ (60000 * (2 * i + 1) + 1) := (aux_exists i).choose_spec

private lemma q_mono : StrictMono q := fun i j h =>
  (q_spec i).2.2.trans_lt ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 60000 * (2 * i + 1) + 1 ≤ 60000 * (2 * j + 1) by omega)).trans_lt (q_spec j).2.1)

private def Q (l k : ℕ) := ∏ i ∈ Ico l k, q i

private lemma Q_lower {l k : ℕ} (h : l ≤ k) : 2 ^ (60000 * (k ^ 2 - l ^ 2)) ≤ Q l k := by
  induction k, h using Nat.le_induction with
  | base => simp [Q]
  | succ k hk ih =>
    have e : 60000 * ((k + 1) ^ 2 - l ^ 2) = 60000 * (k ^ 2 - l ^ 2) + 60000 * (2 * k + 1) := by
      rw [show (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) by ring]
      have := Nat.pow_le_pow_left hk 2
      omega
    rw [e, pow_add, Q, prod_Ico_succ_top hk]
    exact Nat.mul_le_mul ih (q_spec k).2.1.le

private lemma Q_upper (k : ℕ) : Q 0 k ≤ 2 ^ (60000 * k ^ 2 + k) := by
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    rw [show 60000 * (k + 1) ^ 2 + (k + 1) =
        60000 * k ^ 2 + k + (60000 * (2 * k + 1) + 1) by ring,
      pow_add, Q, prod_Ico_succ_top (Nat.zero_le k)]
    exact Nat.mul_le_mul ih (q_spec k).2.2

private lemma mod_product {x y : ℕ} (s : Finset ℕ)
    (h : ∀ i ∈ s, x ≡ y [MOD q i]) : x ≡ y [MOD ∏ i ∈ s, q i] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert i s hi ih =>
    rw [prod_insert hi, ← Nat.modEq_and_modEq_iff_modEq_mul]
    · exact ⟨h i (mem_insert_self _ _), ih fun j hj => h j (mem_insert_of_mem hj)⟩
    · exact Nat.Coprime.prod_right fun j hj => (Nat.coprime_primes (q_spec i).1 (q_spec j).1).2
        fun e => hi (q_mono.injective e ▸ hj)

private lemma primes_many {k : ℕ} (h : Large k) : 4 * count k ≤ #(P k).primesLE := by
  have hk := h.big
  have hn : 4 ≤ P k := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ 21000 * k ^ 2 by nlinarith)
  have b := Chebyshev.pi_ge_of_four_le hn
  rw [div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < P k by omega)))] at b
  have eq : Real.log (P k : ℝ) = (21000 * k ^ 2 : ℕ) * Real.log 2 := by
    rw [P, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [eq, ← mul_assoc] at b
  have hb : P k ≤ (P k).primeCounting * (21000 * k ^ 2) := by
    exact_mod_cast (le_of_mul_le_mul_right b (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  rw [Nat.primesLE_card_eq_primeCounting]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 21000 * k ^ 2 by positivity)
  refine le_trans ?_ hb
  rw [← count_mul]
  nlinarith only [Nat.mul_le_mul_left (count k) (show 4 * (21000 * k ^ 2) ≤ 2 ^ k by
    have := h.exp; omega)]

private structure Pool (k : ℕ) where
  p : Label k ↪ ℕ
  prime : ∀ a, (p a).Prime
  lo : ∀ a, count k ≤ p a
  hi : ∀ a, p a ≤ P k

private lemma pool_exists {k : ℕ} (h : Large k) : Nonempty (Pool k) := by
  have b : card (Label k) ≤ #((P k).primesLE \ range (count k)) := by
    have e := card_le_card_sdiff_add_card (s := (P k).primesLE) (t := range (count k))
    rw [card_range] at e
    simp only [Label, Fintype.card_prod, Fintype.card_fin]
    have := primes_many h
    omega
  obtain ⟨p, hp⟩ := Function.Embedding.exists_of_card_le_finset b
  have hp' (a : Label k) := mem_sdiff.mp (hp (Set.mem_range_self a))
  refine ⟨p, fun a => (Nat.mem_primesLE.mp (hp' a).1).2, ?_,
    fun a => (Nat.mem_primesLE.mp (hp' a).1).1⟩
  intro a
  have ha := (hp' a).2
  rw [mem_range] at ha
  exact not_lt.mp ha

/-! ## Exponent vectors and their fibers -/

private def m (i : ℕ) := q i - 1

private lemma m_pos (i : ℕ) : 0 < m i := Nat.sub_pos_of_lt (q_spec i).1.one_lt

private instance instNeZeroM (i : ℕ) : NeZero (m i) := ⟨(m_pos i).ne'⟩

private abbrev G (k : ℕ) := (i : Fin k) → ZMod (m i)

private lemma card_G (k : ℕ) : card (G k) ≤ Q 0 k := by
  simp only [G, Fintype.card_pi, ZMod.card, Fin.prod_univ_eq_prod_range m, Q, Nat.Ico_zero_eq_range]
  exact Finset.prod_le_prod fun i _ => Nat.sub_le _ _

private def powerEquiv (i : ℕ) : Multiplicative (ZMod (m i)) ≃* (ZMod (q i))ˣ := by
  letI : Fact (q i).Prime := ⟨(q_spec i).1⟩
  have e : m i = Nat.card (ZMod (q i))ˣ := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]; rfl
  rw [e]
  exact zmodCyclicMulEquiv (ZMod.isCyclic_units_prime (q_spec i).1)

private def power (i : ℕ) (x : ZMod (m i)) : ZMod (q i) := powerEquiv i (.ofAdd x)

private lemma power_add (i : ℕ) (a b : ZMod (m i)) :
    power i (a + b) = power i a * power i b := by
  simp [power, ofAdd_add]

private def coord (p i : ℕ) : ZMod (m i) :=
  if h : p.Coprime (q i) then ((powerEquiv i).symm (ZMod.unitOfCoprime p h)).toAdd else 0

private lemma power_coord {k : ℕ} (h : Large k) (s : Pool k) (a : Label k) {i : ℕ} (hi : i < k) :
    power i (coord (s.p a) i) = s.p a := by
  have hk := h.big
  have e : q i < s.p a := (q_spec i).2.2.trans_lt ((Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show 60000 * (2 * i + 1) + 1 < 21000 * k ^ 2 - k by
      have : 120000 * k + k < 21000 * k ^ 2 := by nlinarith
      omega)).trans_le (s.lo a))
  have c := (Nat.coprime_primes (s.prime a) (q_spec i).1).2 e.ne'
  rw [coord, dite_eq_left c]
  simp [power]

private lemma factors {a b c d : ℕ} (pa : a.Prime) (pc : c.Prime) (pd : d.Prime)
    (e : a * b = c * d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases pa.dvd_mul.mp (show a ∣ c * d by rw [← e]; exact dvd_mul_right _ _) with h | h
  · have := (Nat.prime_dvd_prime_iff_eq pa pc).mp h
    subst c
    exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left pa.pos e⟩
  · have := (Nat.prime_dvd_prime_iff_eq pa pd).mp h
    subst d
    rw [mul_comm c] at e
    exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left pa.pos e⟩

private abbrev Triple (k : ℕ) := Fin 3 → Fin (count k)

private def atRole {k : ℕ} (t : Triple k) (r : Fin 3) : Label k := (r, t r)

private def vec {k : ℕ} (s : Pool k) (a : Label k) : G k := fun i => coord (s.p a) i

private def total {k : ℕ} (s : Pool k) (t : Triple k) : G k :=
  vec s (atRole t 0) + vec s (atRole t 1) + vec s (atRole t 2)

private def value {k : ℕ} (s : Pool k) (t : Triple k) : ℕ :=
  s.p (atRole t 0) * s.p (atRole t 1) * s.p (atRole t 2)

private lemma value_le {k : ℕ} (s : Pool k) (t : Triple k) : value s t ≤ P k ^ 3 := by
  rw [value, pow_succ, sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul (s.hi _) (s.hi _)) (s.hi _)

private lemma value_inj {k : ℕ} (s : Pool k) : Function.Injective (value s) := by
  intro t u e
  have ne (i j : Fin 3) (h : i ≠ j) : s.p (atRole t i) ≠ s.p (atRole u j) :=
    fun eq => h (congrArg Prod.fst (s.p.injective eq))
  have d := (s.prime (atRole t 2)).dvd_mul.mp (show s.p (atRole t 2) ∣ value s u by
    rw [← e]; exact dvd_mul_left _ _)
  have e₂ : s.p (atRole t 2) = s.p (atRole u 2) := by
    rcases d with d | d
    · rcases (s.prime _).dvd_mul.mp d with d | d
      · exact (ne 2 0 (by decide) ((Nat.prime_dvd_prime_iff_eq (s.prime _) (s.prime _)).mp d)).elim
      · exact (ne 2 1 (by decide) ((Nat.prime_dvd_prime_iff_eq (s.prime _) (s.prime _)).mp d)).elim
    · exact (Nat.prime_dvd_prime_iff_eq (s.prime _) (s.prime _)).mp d
  rw [value, value, e₂] at e
  have e' := Nat.eq_of_mul_eq_mul_right (s.prime _).pos e
  rcases factors (s.prime _) (s.prime _) (s.prime _) e' with ⟨e₀, e₁⟩ | ⟨e₀, _⟩
  · funext r
    fin_cases r
    · exact congrArg Prod.snd (s.p.injective e₀)
    · exact congrArg Prod.snd (s.p.injective e₁)
    · exact congrArg Prod.snd (s.p.injective e₂)
  · exact (ne 0 1 (by decide) e₀).elim

private lemma value_mod {k : ℕ} (h : Large k) (s : Pool k) {t u : Triple k}
    (eq : total s t = total s u) : value s t ≡ value s u [MOD Q 0 k] := by
  apply mod_product
  intro i hi
  have hi' := (mem_Ico.mp hi).2
  have e := congrArg (power i) (congrFun eq ⟨i, hi'⟩)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [total, vec, Pi.add_apply, power_add, power_coord h s _ hi', value, Nat.cast_mul]
    using e

/-- Two triples in the same fiber that share a label coincide. Cancelling the common
factor leaves two products smaller than the modulus. -/
private lemma fiber_disjoint {k : ℕ} (h : Large k) (s : Pool k) {t u : Triple k}
    (eq : total s t = total s u) {r : Fin 3} (hr : t r = u r) : t = u := by
  have hk := h.big
  have upper : P k * P k < Q 0 k := by
    rw [P, ← pow_add]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) (by simp; nlinarith))
      (Q_lower (Nat.zero_le k))
  have aux (a b : Fin 3) (ht : ∀ v : Triple k,
      total s v = vec s (atRole v a) + vec s (atRole v b) + vec s (atRole v r))
      (hv : ∀ v : Triple k,
      value s v = s.p (atRole v a) * s.p (atRole v b) * s.p (atRole v r)) : t = u := by
    have er : atRole t r = atRole u r := Prod.ext rfl hr
    rw [ht, ht u, er, add_left_inj] at eq
    have e : s.p (atRole t a) * s.p (atRole t b) ≡ s.p (atRole u a) * s.p (atRole u b)
        [MOD Q 0 k] := by
      apply mod_product
      intro i hi
      have hi' := (mem_Ico.mp hi).2
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [vec, Pi.add_apply, power_add, power_coord h s _ hi', Nat.cast_mul]
        using congrArg (power i) (congrFun eq ⟨i, hi'⟩)
    have bound (x y : Label k) := (Nat.mul_le_mul (s.hi x) (s.hi y)).trans_lt upper
    apply value_inj s
    rw [hv, hv u, er, e.eq_of_lt_of_lt (bound _ _) (bound _ _)]
  fin_cases r
  · exact aux 1 2 (fun v => by rw [total, add_assoc, add_comm]; rfl)
      (fun v => by rw [value, mul_assoc, mul_comm]; rfl)
  · exact aux 0 2 (fun v => by rw [total, add_right_comm]; rfl)
      (fun v => by rw [value, mul_right_comm]; rfl)
  · exact aux 0 1 (fun _ => rfl) (fun _ => rfl)

private def fiber {k : ℕ} (s : Pool k) (x : G k) := univ.filter fun t => total s t = x

private def heavy {k : ℕ} (s : Pool k) := univ.filter fun x => card (Trial k) ≤ #(fiber s x)

private lemma fiber_bound {k : ℕ} (h : Large k) (s : Pool k) (x : G k) :
    #(fiber s x) * Q 0 k ≤ 2 * P k ^ 3 := by
  have hk := h.big
  have bound : #(fiber s x) ≤ P k ^ 3 / Q 0 k + 1 := by
    rw [← card_range (P k ^ 3 / Q 0 k + 1)]
    refine card_le_card_of_injOn (fun t => value s t / Q 0 k)
      (fun t _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (value_le s t)))) ?_
    intro t ht u hu e
    have eq := value_mod h s (((mem_filter.mp ht).2).trans (mem_filter.mp hu).2.symm)
    apply value_inj s
    change value s t / Q 0 k = value s u / Q 0 k at e
    calc
      _ = _ := (Nat.mod_add_div (value s t) (Q 0 k)).symm
      _ = value s u := by rw [e, show value s t % Q 0 k = value s u % Q 0 k from eq,
        Nat.mod_add_div]
  have qle : Q 0 k ≤ P k ^ 3 := by
    rw [P, ← pow_mul]
    exact (Q_upper k).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith))
  refine (Nat.mul_le_mul_right _ bound).trans ?_
  rw [Nat.succ_mul, two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) qle

private lemma heavy_many {k : ℕ} (h : Large k) (s : Pool k) :
    card (G k) ≤ 2 ^ (4 * k) * #(heavy s) := by
  have hk := h.big
  have size : card (Triple k) = count k ^ 3 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have small : 2 * (card (G k) * card (Trial k)) ≤ card (Triple k) := by
    rw [Fintype.card_fin, size, count, ← pow_mul]
    refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ ((card_G k).trans (Q_upper k)))).trans ?_
    rw [← pow_add, ← pow_succ']
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have : 5 * k + 1 ≤ 1200 * k ^ 2 := by nlinarith
    omega
  have total_card : card (Triple k) = ∑ x, #(fiber s x) := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f := total s) (fun _ _ => mem_univ _)
  have big : card (Triple k) ≤ 2 * ∑ x ∈ heavy s, #(fiber s x) := by
    have ht := sum_filter_add_sum_filter_not (s := (univ : Finset (G k)))
      (fun x => card (Trial k) ≤ #(fiber s x)) (fun x => #(fiber s x))
    have hs : (∑ x ∈ univ.filter (fun x => ¬card (Trial k) ≤ #(fiber s x)), #(fiber s x)) ≤
        card (G k) * card (Trial k) := by
      exact (sum_le_card_nsmul _ _ _ fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le).trans
        (Nat.mul_le_mul_right _ (card_le_univ _))
    unfold heavy
    omega
  have b : card (Triple k) * Q 0 k ≤ 2 * (#(heavy s) * (2 * P k ^ 3)) := by
    refine (Nat.mul_le_mul_right _ big).trans ?_
    rw [mul_assoc, sum_mul]
    exact Nat.mul_le_mul_left 2 (sum_le_card_nsmul _ _ _ fun x _ => fiber_bound h s x)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < card (Triple k) by rw [size, count]; positivity)
  refine (Nat.mul_le_mul_left _ (card_G k)).trans (b.trans ?_)
  rw [size, ← count_mul, mul_pow]
  calc
    _ = count k ^ 3 * (2 ^ (3 * k + 2) * #(heavy s)) := by
      rw [pow_add, mul_comm 3 k, pow_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

private lemma translates {k : ℕ} (h : Large k) (s : Pool k) :
    ∃ d : Shift k → G k, ∀ x, ∃ g, x - d g ∈ heavy s := by
  classical
  have small : card (G k) < 2 ^ (2 ^ k) :=
    ((card_G k).trans (Q_upper k)).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by
      have := h.exp; have := h.big; nlinarith))
  let good (x : G k) := (heavy s).image fun y => fun _ : Unit => x - y
  have size (x : G k) : #(good x) = #(heavy s) := by
    have inj : Function.Injective (fun y : G k => fun _ : Unit => x - y) :=
      fun _ _ e => sub_right_injective (congrFun e ())
    exact card_image_of_injective _ inj
  obtain ⟨d, hd⟩ := hit _ _ small (show card (Shift k) = 2 ^ (4 * k) * 2 ^ k by
    rw [Fintype.card_fin, ← pow_add, show 4 * k + k = 5 * k by omega])
    (fun _ p => p.1) (fun _ _ _ e => Prod.ext e (Subsingleton.elim _ _)) (fun x _ => good x)
    _ (fun x _ => size x) (by rw [← size 0]; exact card_le_univ _)
    (by rw [Fintype.card_fun, Fintype.card_unit, pow_one]; exact heavy_many h s)
  refine ⟨d, fun x => ?_⟩
  obtain ⟨g, hg⟩ := hd x
  obtain ⟨y, hy, e⟩ := mem_image.mp hg
  have ey : x - y = d g := congrFun e ()
  exact ⟨g, by rwa [← ey, sub_sub_cancel]⟩

/-! ## Mixed radix digits

Each digit uses less than half of its radix. When adding three, the freedom to lift a
residue gives an exact sum prescribed in advance, including its outgoing carry. -/

private lemma next_digit {x b n : ℕ} (h : x ≡ n [MOD b]) {c : ℕ} (hc : 0 < c) :
    ∃ u, ∀ y, y ≡ u [MOD c] → x + b * y ≡ n [MOD b * c] := by
  refine ⟨n / b + (c - 1) * (x / b), fun y hy => ((hy.mul_left' b).add_left x).trans ?_⟩
  have he : x + b * (n / b + (c - 1) * (x / b)) = n + b * c * (x / b) := by
    have e : x % b = n % b := h
    rw [show c = c - 1 + 1 from (Nat.sub_add_cancel hc).symm] at *
    simp only [Nat.add_sub_cancel]
    nlinarith only [Nat.mod_add_div x b, Nat.mod_add_div n b, e]
  rw [he]
  exact Nat.add_mul_mod_self_left _ _ _

private lemma combine_small {a b x y : ℕ} (hx : 2 * x < a) (hy : 2 * y < b) :
    2 * (x + a * y) < a * b := by
  nlinarith only [hx, Nat.mul_le_mul_left a hy]

private lemma split_pair {a x y z w p q' r s : ℕ} (hx : 2 * x < a) (hy : 2 * y < a)
    (hz : 2 * z < a) (hw : 2 * w < a)
    (e : x + a * p + (y + a * q') = z + a * r + (w + a * s)) :
    x + y = z + w ∧ p + q' = r + s := by
  have e' : x + y + a * (p + q') = z + w + a * (r + s) := by
    simpa only [mul_add, add_add_add_comm x (a * p) y (a * q'),
      add_add_add_comm z (a * r) w (a * s)] using e
  have h := congrArg (· % a) e'
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show x + y < a by omega), Nat.mod_eq_of_lt (show z + w < a by omega)] at h
  rw [h, add_right_inj] at e'
  exact ⟨h, Nat.eq_of_mul_eq_mul_left (by omega) e'⟩

private lemma lift_three {b : ℕ} (hb : 0 < b) (n : ℕ) :
    ∃ t, t ≡ n [MOD 16 * b] ∧ ∀ x y z : ℕ, x < b → y < b → z < b →
      x + y + z ≡ n [MOD b] → ∃ a d c : ℕ, 2 * a < 16 * b ∧ 2 * d < 16 * b ∧
        2 * c < 16 * b ∧ a % b = x ∧ d % b = y ∧ c % b = z ∧ a + d + c = t := by
  let t := 3 * b + (n + 13 * b) % (16 * b)
  have ht : t ≡ n [MOD 16 * b] := by
    unfold t Nat.ModEq
    rw [Nat.add_mod_mod, show 3 * b + (n + 13 * b) = n + 16 * b by omega, Nat.add_mod_right]
  refine ⟨t, ht, fun x y z hx hy hz e => ?_⟩
  have tlo : x + y + z ≤ t := by unfold t; omega
  have thi : t < 19 * b := by
    have := Nat.mod_lt (n + 13 * b) (show 0 < 16 * b by omega)
    unfold t
    omega
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' tlo).mp (e.trans (ht.of_dvd (dvd_mul_left b 16)).symm)
  have hj' : j ≤ 18 := by
    by_contra! h
    have := Nat.mul_le_mul_left b h
    omega
  let a := min j 7
  let d := min (j - a) 7
  let c := j - a - d
  have bounds : a ≤ 7 ∧ d ≤ 7 ∧ c ≤ 7 ∧ a + d + c = j := by unfold c d a; omega
  have sm (v w : ℕ) (hv : v < b) (hw : w ≤ 7) : 2 * (v + b * w) < 16 * b := by
    have := Nat.mul_le_mul_left b hw
    omega
  refine ⟨x + b * a, y + b * d, z + b * c, sm x a hx bounds.1, sm y d hy bounds.2.1,
    sm z c hz bounds.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
  · rw [← bounds.2.2.2, mul_add, mul_add] at hj
    omega

private abbrev Mark := Fin 4 × ℕ

private structure Slot where
  base : ℕ
  fits : Mark → ℕ → Prop
  zero : fits (3, 0) 0
  small : ∀ {a x}, fits a x → 2 * x < base
  full : ∀ n, ∃ t, t ≡ n [MOD base] ∧ ∀ a b c, ∃ x y z,
    fits (0, a) x ∧ fits (1, b) y ∧ fits (2, c) z ∧ x + y + z = t

private def Collision (S : Slot) (a b c d : Mark) : Prop :=
  ∃ w x y z, S.fits a w ∧ S.fits b x ∧ S.fits c y ∧ S.fits d z ∧ w + x = y + z

private def join (S T : Slot) : Slot where
  base := S.base * T.base
  fits a z := ∃ x y, S.fits a x ∧ T.fits a y ∧ z = x + S.base * y
  zero := ⟨0, 0, S.zero, T.zero, by simp⟩
  small := by
    rintro _ _ ⟨x, y, hx, hy, rfl⟩
    exact combine_small (S.small hx) (T.small hy)
  full := by
    intro n
    obtain ⟨u, hu, su⟩ := S.full n
    obtain ⟨r, hr⟩ := next_digit hu (T.small T.zero)
    obtain ⟨v, hv, tv⟩ := T.full r
    refine ⟨_, hr v hv, fun a b c => ?_⟩
    obtain ⟨x, y, z, hx, hy, hz, ex⟩ := su a b c
    obtain ⟨p, q', r', hp, hq, hr', ep⟩ := tv a b c
    exact ⟨_, _, _, ⟨x, p, hx, hp, rfl⟩, ⟨y, q', hy, hq, rfl⟩, ⟨z, r', hz, hr', rfl⟩,
      by rw [← ex, ← ep]; ring⟩

private lemma separate {S T : Slot} {a b c d : Mark} (e : Collision (join S T) a b c d) :
    Collision S a b c d ∧ Collision T a b c d := by
  obtain ⟨_, _, _, _, ⟨w, p, hw, hp, rfl⟩, ⟨x, q', hx, hq, rfl⟩, ⟨y, r, hy, hr, rfl⟩,
    ⟨z, s, hz, hs, rfl⟩, eq⟩ := e
  obtain ⟨h, h'⟩ := split_pair (S.small hw) (S.small hx) (S.small hy) (S.small hz) eq
  exact ⟨⟨w, x, y, z, hw, hx, hy, hz, h⟩, ⟨p, q', r, s, hp, hq, hr, hs, h'⟩⟩

private def slot {b : ℕ} (hb : 0 < b) (f : Mark → ℕ → Prop) (hf : f (3, 0) 0)
    (cover : ∀ n a c d, ∃ x y z : ℕ, x < b ∧ y < b ∧ z < b ∧ f (0, a) x ∧
      f (1, c) y ∧ f (2, d) z ∧ x + y + z ≡ n [MOD b]) : Slot where
  base := 16 * b
  fits a x := 2 * x < 16 * b ∧ f a (x % b)
  zero := ⟨by omega, by simpa using hf⟩
  small := And.left
  full := by
    intro n
    obtain ⟨t, ht, h⟩ := lift_three hb n
    refine ⟨t, ht, fun a c d => ?_⟩
    obtain ⟨x, y, z, hx, hy, hz, fx, fy, fz, e⟩ := cover n a c d
    obtain ⟨p, q', r, hp, hq, hr, ep, eq, er, et⟩ := h x y z hx hy hz e
    exact ⟨p, q', r, ⟨hp, ep.symm ▸ fx⟩, ⟨hq, eq.symm ▸ fy⟩, ⟨hr, er.symm ▸ fz⟩, et⟩

/-! ## Tags

A role not present in a pair comparison gives us two unobstructed coordinates:
the identifier and its square. To rule out comparisons involving all three roles we
use three cyclic rotations of a mask. Its two nontrivial sets `D` and `U` sum onto
all residues modulo 18, but neither `D` nor `D + D` meets `U`. Role 3 pads with zeros. -/

private abbrev D (x : ℕ) := x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 12
private abbrev U (x : ℕ) := x = 5 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨
  x = 14 ∨ x = 16 ∨ x = 17

private def color (j : Fin 3) (r : Fin 4) : Fin 3 :=
  if r = 3 then 0 else ⟨(r.val + 3 - j.val) % 3, Nat.mod_lt _ (by decide)⟩

private def mask (r : Fin 3) (x : ℕ) : Prop :=
  if r = 0 then x = 0 else if r = 1 then D x else U x

private lemma mask_full (j : Fin 3) (n : ℕ) : ∃ x y z : ℕ, x < 18 ∧ y < 18 ∧ z < 18 ∧
    mask (color j 0) x ∧ mask (color j 1) y ∧ mask (color j 2) z ∧ x + y + z ≡ n [MOD 18] := by
  have cover : ∀ t : Fin 18, ∃ a b : Fin 18, D a ∧ U b ∧ (a.val + b.val) % 18 = t.val := by
    decide +kernel
  obtain ⟨a, b, ha, hb, e⟩ := cover ⟨n % 18, Nat.mod_lt _ (by decide)⟩
  change (a.val + b.val) % 18 = n % 18 at e
  fin_cases j
  · exact ⟨0, a, b, by decide, a.isLt, b.isLt, rfl, ha, hb, by rwa [zero_add]⟩
  · exact ⟨b, 0, a, b.isLt, by decide, a.isLt, hb, rfl, ha, by rwa [add_zero, add_comm]⟩
  · exact ⟨a, b, 0, a.isLt, b.isLt, by decide, ha, hb, rfl, by rwa [add_zero]⟩

private def maskSlot (j : Fin 3) : Slot :=
  slot (by decide : 0 < 18) (fun a => mask (color j a.1)) (by simp [color, mask])
    (fun n _ _ _ => mask_full j n)

private abbrev low (a b : Fin 3) :=
  (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
private abbrev high (a b : Fin 3) := (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

private lemma mask_excludes {a b c d : Fin 3} (h : low a b) (h' : high c d)
    {w x y z : ℕ} (hw : mask a w) (hx : mask b x) (hy : mask c y) (hz : mask d z)
    (e : w + x ≡ y + z [MOD 18]) : False := by
  have left : D w ∧ D x := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hw, hx⟩
    · exact ⟨Or.inl hw, hx⟩
    · exact ⟨hw, Or.inl hx⟩
  have right : U (y + z) := by
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show y = 0 from hy, zero_add]; exact hz
    · rw [show z = 0 from hz, add_zero]; exact hy
  unfold Nat.ModEq at e
  unfold D at left
  unfold U at right
  omega

private lemma absent {a b c d : Mark} (h : ∀ j, Collision (maskSlot j) a b c d) :
    ∃ j : Fin 3, a.1 ≠ j.castSucc ∧ b.1 ≠ j.castSucc ∧ c.1 ≠ j.castSucc ∧ d.1 ≠ j.castSucc := by
  have cases' : ∀ r s t u : Fin 4, ∃ j : Fin 3,
      (r ≠ j.castSucc ∧ s ≠ j.castSucc ∧ t ≠ j.castSucc ∧ u ≠ j.castSucc) ∨
      (low (color j r) (color j s) ∧ high (color j t) (color j u)) ∨
      (high (color j r) (color j s) ∧ low (color j t) (color j u)) := by
    decide +kernel
  obtain ⟨j, e⟩ := cases' a.1 b.1 c.1 d.1
  obtain ⟨w, x, y, z, ⟨_, hw⟩, ⟨_, hx⟩, ⟨_, hy⟩, ⟨_, hz⟩, eq⟩ := h j
  have he : w % 18 + x % 18 ≡ y % 18 + z % 18 [MOD 18] := by
    unfold Nat.ModEq
    rw [← Nat.add_mod, ← Nat.add_mod, eq]
  rcases e with e | ⟨e, e'⟩ | ⟨e, e'⟩
  · exact ⟨j, e⟩
  · exact (mask_excludes e e' hw hx hy hz he).elim
  · exact (mask_excludes e' e hy hz hw hx he.symm).elim

private def moment {b : ℕ} (hb : 0 < b) (j : Fin 3) (f : ℕ → ℕ) (hf : f 0 = 0) : Slot :=
  slot hb (fun a x => a.1 ≠ j.castSucc → x = f a.2 % b) (by simp [hf]) (by
    intro n a c d
    let : NeZero b := ⟨hb.ne'⟩
    let x : ZMod b := f a
    let y : ZMod b := f c
    let z : ZMod b := f d
    have sol : ∃ p q' r : ZMod b, (0 ≠ j.castSucc → p = x) ∧ (1 ≠ j.castSucc → q' = y) ∧
        (2 ≠ j.castSucc → r = z) ∧ p + q' + r = n := by
      fin_cases j
      · exact ⟨n - y - z, y, z, fun h => (h rfl).elim, fun _ => rfl, fun _ => rfl, by abel⟩
      · exact ⟨x, n - x - z, z, fun _ => rfl, fun h => (h rfl).elim, fun _ => rfl, by abel⟩
      · exact ⟨x, y, n - x - y, fun _ => rfl, fun _ => rfl, fun h => (h rfl).elim, by abel⟩
    obtain ⟨p, q', r, hp, hq, hr, e⟩ := sol
    refine ⟨p.val, q'.val, r.val, p.val_lt, q'.val_lt, r.val_lt, fun h => ?_, fun h => ?_,
      fun h => ?_, ?_⟩
    · rw [hp h, ZMod.val_natCast]
    · rw [hq h, ZMod.val_natCast]
    · rw [hr h, ZMod.val_natCast]
    · apply (ZMod.natCast_eq_natCast_iff _ _ b).mp
      simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using e)

private lemma recover {b : ℕ} {hb : 0 < b} {j : Fin 3} {f : ℕ → ℕ} {hf : f 0 = 0}
    {a c d e : Mark} (h : Collision (moment hb j f hf) a c d e)
    (ha : a.1 ≠ j.castSucc) (hc : c.1 ≠ j.castSucc) (hd : d.1 ≠ j.castSucc) (he : e.1 ≠ j.castSucc)
    (h₁ : f a.2 + f c.2 < b) (h₂ : f d.2 + f e.2 < b) :
    f a.2 + f c.2 = f d.2 + f e.2 := by
  obtain ⟨w, x, y, z, ⟨_, hw⟩, ⟨_, hx⟩, ⟨_, hy⟩, ⟨_, hz⟩, eq⟩ := h
  apply Nat.ModEq.eq_of_lt_of_lt (m := b) _ h₁ h₂
  unfold Nat.ModEq
  rw [Nat.add_mod, Nat.add_mod (f d.2) _ b, ← hw ha, ← hx hc, ← hy hd, ← hz he,
    ← Nat.add_mod, ← Nat.add_mod, eq]

private def size (i : ℕ) := 2 ^ (48 * (i + 1))
private lemma size_pos (i : ℕ) : 0 < size i := Nat.two_pow_pos _

private def row (i : ℕ) (j : Fin 3) : Slot := join (maskSlot j)
  (join (moment (size_pos i) j id rfl) (moment (size_pos i) j (· ^ 2) (by decide)))

private def tags (i : ℕ) : Slot := join (row i 0) (join (row i 1) (row i 2))

private lemma moments {a b c d : ℕ} (h : a + b = c + d) (e : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have he : ((a : ℤ) - c) * (a - d) = 0 := by
    have h' : (a : ℤ) + b = c + d := by exact_mod_cast h
    have e' : (a : ℤ) ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := by exact_mod_cast e
    nlinarith [congrArg (fun x : ℤ => x ^ 2) h']
  rcases mul_eq_zero.mp he with h | h <;> omega

private lemma tag_match {i : ℕ} {a b c d : Mark} (h : Collision (tags i) a b c d)
    (ha : 2 * a.2 ^ 2 < size i) (hb : 2 * b.2 ^ 2 < size i)
    (hc : 2 * c.2 ^ 2 < size i) (hd : 2 * d.2 ^ 2 < size i) :
    (a.2 = c.2 ∧ b.2 = d.2) ∨ (a.2 = d.2 ∧ b.2 = c.2) := by
  have all (j : Fin 3) : Collision (row i j) a b c d := by
    fin_cases j
    · exact (separate h).1
    · exact (separate (separate h).2).1
    · exact (separate (separate h).2).2
  obtain ⟨j, ea, eb, ec, ed⟩ := absent (fun j => (separate (all j)).1)
  obtain ⟨e, f⟩ := separate (separate (all j)).2
  have le (x : ℕ) : x ≤ x ^ 2 := Nat.le_self_pow (by decide) x
  exact moments (recover e ea eb ec ed (by simp; linarith [le a.2, le b.2])
    (by simp; linarith [le c.2, le d.2]))
    (recover f ea eb ec ed (by omega) (by omega))

/-! ## Blocks and words -/

private def base (i : ℕ) := 16 * m i * (tags i).base
private def B (k : ℕ) := ∏ i ∈ range k, base i

private lemma tags_base (i : ℕ) : (tags i).base = (288 * (16 * size i * (16 * size i))) ^ 3 := by
  change 288 * (16 * size i * (16 * size i)) *
    (288 * (16 * size i * (16 * size i)) * (288 * (16 * size i * (16 * size i)))) = _
  ring

private lemma tags_upper (i : ℕ) : 16 * (tags i).base ≤ 2 ^ (350 * (i + 1)) := by
  rw [tags_base, size]
  calc
    _ ≤ 2 ^ 4 * (2 ^ 9 * (2 ^ 4 * 2 ^ (48 * (i + 1)) * (2 ^ 4 * 2 ^ (48 * (i + 1))))) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide)) _)
    _ ≤ _ := by
      simp only [← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

private lemma base_le (i : ℕ) : base i ≤ 2 ^ (130000 * (i + 1)) := by
  rw [base, mul_right_comm]
  have hm : m i ≤ 2 ^ (60000 * (2 * i + 1) + 1) := (Nat.sub_le _ _).trans (q_spec i).2.2
  refine (Nat.mul_le_mul (tags_upper i) hm).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

private lemma base_ge (i : ℕ) : 16 ≤ base i := by
  have t : 1 ≤ (tags i).base := (tags i).small (tags i).zero
  exact (Nat.le_mul_of_pos_right _ (m_pos i)).trans (Nat.le_mul_of_pos_right _ t)

private lemma B_succ (k : ℕ) : B (k + 1) = B k * base k := prod_range_succ _ _

private lemma B_pos (k : ℕ) : 0 < B k := by
  exact prod_pos fun i _ => lt_of_lt_of_le (by decide : 0 < 16) (base_ge i)

private lemma B_dvd {k l : ℕ} (h : k ≤ l) : B k ∣ B l :=
  ⟨_, (prod_range_mul_prod_Ico base h).symm⟩

private lemma B_mono : StrictMono B := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [B_succ]
  have := Nat.mul_le_mul_left (B k) (base_ge k)
  have := B_pos k
  omega

private lemma B_le (k : ℕ) : B k ≤ 2 ^ (130000 * k ^ 2) := by
  induction k with
  | zero => simp [B]
  | succ k ih =>
    rw [B_succ]
    refine (Nat.mul_le_mul ih (base_le k)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith)

private def Valid (i : ℕ) (a : Mark) (v : ZMod (m i)) (d : ℕ) : Prop :=
  ∃ x y : ℕ, 2 * x < 16 * m i ∧ (x : ZMod (m i)) = v ∧ (tags i).fits a y ∧ d = x + 16 * m i * y

private lemma Valid.small {i : ℕ} {a : Mark} {v : ZMod (m i)} {d : ℕ} (h : Valid i a v d) :
    2 * d < base i := by
  obtain ⟨x, y, hx, _, hy, rfl⟩ := h
  exact combine_small hx ((tags i).small hy)

private lemma Valid.cast {i : ℕ} {a : Mark} {v : ZMod (m i)} {d : ℕ} (h : Valid i a v d) :
    (d : ZMod (m i)) = v := by
  obtain ⟨x, y, _, e, _, rfl⟩ := h
  simp [e]

private lemma valid_zero (i : ℕ) : Valid i (3, 0) 0 0 :=
  ⟨0, 0, by have := m_pos i; omega, by simp, (tags i).zero, by simp⟩

private lemma collide {i w x y z : ℕ} {a b c d : Mark} {u v p r : ZMod (m i)}
    (hw : Valid i a u w) (hx : Valid i b v x) (hy : Valid i c p y) (hz : Valid i d r z)
    (e : w + x = y + z) : Collision (tags i) a b c d ∧ u + v = p + r := by
  have he : u + v = p + r := by
    rw [← hw.cast, ← hx.cast, ← hy.cast, ← hz.cast, ← Nat.cast_add, ← Nat.cast_add, e]
  obtain ⟨_, s, wa, _, hs, rfl⟩ := hw
  obtain ⟨_, t, xa, _, ht, rfl⟩ := hx
  obtain ⟨_, k, ya, _, hk, rfl⟩ := hy
  obtain ⟨_, l, za, _, hl, rfl⟩ := hz
  exact ⟨⟨s, t, k, l, hs, ht, hk, hl, (split_pair wa xa ya za e).2⟩, he⟩

private lemma block_full (i n : ℕ) : ∃ t, t ≡ n [MOD base i] ∧ ∀ a b c (u v w : ZMod (m i)),
    u + v + w = n → ∃ x y z, Valid i (0, a) u x ∧ Valid i (1, b) v y ∧
      Valid i (2, c) w z ∧ x + y + z = t := by
  obtain ⟨p, hp, lp⟩ := lift_three (m_pos i) n
  obtain ⟨r, hr⟩ := next_digit hp ((tags i).small (tags i).zero)
  obtain ⟨s, hs, ts⟩ := (tags i).full r
  refine ⟨_, hr s hs, fun a b c u v w e => ?_⟩
  have he : u.val + v.val + w.val ≡ n [MOD m i] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using e
  obtain ⟨x, y, z, hx, hy, hz, ex, ey, ez, et⟩ := lp _ _ _ u.val_lt v.val_lt w.val_lt he
  obtain ⟨d, f, g, hd, hf, hg, es⟩ := ts a b c
  have cast (j : ℕ) (α : ZMod (m i)) (h : j % m i = α.val) : (j : ZMod (m i)) = α := by
    apply ZMod.val_injective
    rwa [ZMod.val_natCast]
  exact ⟨_, _, _, ⟨x, d, hx, cast _ _ ex, hd, rfl⟩, ⟨y, f, hy, cast _ _ ey, hf, rfl⟩,
    ⟨z, g, hz, cast _ _ ez, hg, rfl⟩, by rw [← et, ← es]; ring⟩

private def digit (n i : ℕ) := n % B (i + 1) / B i

private lemma decompose (n i : ℕ) : n % B (i + 1) = n % B i + B i * digit n i := by
  rw [digit, ← Nat.mod_mod_of_dvd n (B_dvd (Nat.le_succ i)), Nat.mod_add_div]

private lemma digit_extend {n i k t : ℕ} (hi : i < k) :
    digit (n + B k * t) i = digit n i := by
  have h : n + B k * t ≡ n [MOD B k] := Nat.add_mul_mod_self_left _ _ _
  exact congrArg (· / B i) (h.of_dvd (B_dvd hi) : (n + B k * t) % B (i + 1) = n % B (i + 1))

private abbrev Vector := (i : ℕ) → ZMod (m i)

private def Prefix (k : ℕ) (a : Mark) (v : Vector) (n : ℕ) :=
  ∀ i < k, Valid i a (v i) (digit n i)

private lemma Prefix.small {k n : ℕ} {a : Mark} {v : Vector} (h : Prefix k a v n)
    {i : ℕ} (hi : i ≤ k) : 2 * (n % B i) < B i := by
  induction i with
  | zero => simp [B, Nat.mod_one]
  | succ i ih =>
    rw [decompose, B_succ]
    exact combine_small (ih (by omega)) (h i hi).small

private lemma prefix_step {k n d : ℕ} {a : Mark} {v : Vector} (hn : 2 * n < B k)
    (h : Prefix k a v n) (hd : Valid k a (v k) d) :
    2 * (n + B k * d) < B (k + 1) ∧ Prefix (k + 1) a v (n + B k * d) := by
  have sm := combine_small hn hd.small
  rw [← B_succ] at sm
  refine ⟨sm, fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · rw [digit_extend hi]; exact h _ hi
  · rw [digit, Nat.mod_eq_of_lt (show n + B i * d < B (i + 1) by omega),
      Nat.add_mul_div_left _ _ (B_pos _), Nat.div_eq_of_lt (by omega), zero_add]
    exact hd

private lemma prefix_full (k n : ℕ) : ∃ (t : ℕ) (v : Vector), t ≡ n [MOD B k] ∧
    ∀ a b c (u w p : Vector), (∀ i < k, u i + w i + p i = v i) →
      ∃ x y z, 2 * x < B k ∧ 2 * y < B k ∧ 2 * z < B k ∧ Prefix k (0, a) u x ∧
        Prefix k (1, b) w y ∧ Prefix k (2, c) p z ∧ x + y + z = t := by
  induction k with
  | zero =>
    exact ⟨0, 0, by simp [B, Nat.ModEq, Nat.mod_one], fun _ _ _ _ _ _ _ =>
      ⟨0, 0, 0, by simp [B, Prefix]⟩⟩
  | succ k ih =>
    obtain ⟨t, v, ht, pv⟩ := ih
    obtain ⟨r, hr⟩ := next_digit ht (lt_of_lt_of_le (by decide : 0 < 16) (base_ge k))
    obtain ⟨s, hs, ps⟩ := block_full k r
    refine ⟨t + B k * s, Function.update v k r, by rw [B_succ]; exact hr _ hs,
      fun a b c u w p h => ?_⟩
    obtain ⟨x, y, z, hx, hy, hz, px, py, pz, et⟩ := pv a b c u w p fun i hi => by
      simpa only [Function.update_of_ne hi.ne] using h i (by omega)
    obtain ⟨d, f, g, hd, hf, hg, es⟩ := ps a b c (u k) (w k) (p k) (by
      simpa only [Function.update_self] using h k (by omega))
    obtain ⟨sx, ex⟩ := prefix_step hx px hd
    obtain ⟨sy, ey⟩ := prefix_step hy py hf
    obtain ⟨sz, ez⟩ := prefix_step hz pz hg
    exact ⟨_, _, _, sx, sy, sz, ex, ey, ez, by rw [← et, ← es]; ring⟩

/-! ## Choosing one encoding per prime

For a fixed prime and shift the main residues are fixed. A ticket specifies only the
shift, the terminal part, and the quotient of each block by its main modulus. We can
discard labels whose ticket does not give a valid word. -/

private def code (k : ℕ) (g : Shift k) (r : Fin 3) := 3 * (2 ^ (5 * k) + g.val) + r.val
private def mark (k : ℕ) (g : Shift k) (r : Fin 3) : Mark := (r.castSucc, code k g r)

private structure Level (k : ℕ) where
  pool : Pool k
  delta : Shift k → G k
  cover : ∀ x, ∃ g, x - delta g ∈ heavy pool

private def offset {k : ℕ} (s : Level k) (g : Shift k) (r : Fin 3) : Vector :=
  fun i => if hi : i < k then if r = 0 then s.delta g ⟨i, hi⟩ else 0 else 0

private def signal {k : ℕ} (s : Level k) (a : Label k) (g : Shift k) : Vector :=
  fun i => coord (s.pool.p a) i + offset s g a.1 i

private def Allowed {k : ℕ} (s : Level k) (a : Label k) (g : Shift k) (n : ℕ) :=
  n < 4 * B (k + 1) ∧ Prefix k (mark k g a.1) (signal s a g) n

private abbrev Ticket (k : ℕ) := Shift k × Fin (4 * base k) × (Fin k → Fin (2 ^ (350 * k)))

private def ticket {k : ℕ} (g : Shift k) (n : ℕ) : Ticket k :=
  (g, ⟨n / B k % (4 * base k), Nat.mod_lt _ (by have := base_ge k; omega)⟩,
    fun i => ⟨digit n i / m i % 2 ^ (350 * k), Nat.mod_lt _ (by positivity)⟩)

private lemma ticket_card {k : ℕ} (h : Large k) : card (Fin 3 → Ticket k) ≤ 2 ^ (1800 * k ^ 2) := by
  have hk := h.big
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 4 (base_le k)))) _).trans ?_
  rw [show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  nlinarith

private lemma div_bound {i n k : ℕ} (hi : i < k) : digit n i / m i < 2 ^ (350 * k) := by
  have lt : digit n i < base i := by
    rw [digit, B_succ, Nat.mod_mul_right_div_self]
    exact Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 16) (base_ge _))
  apply (Nat.div_lt_iff_lt_mul (m_pos _)).mpr
  apply lt_of_lt_of_le lt
  rw [base, mul_right_comm]
  exact Nat.mul_le_mul_right _ ((tags_upper i).trans (Nat.pow_le_pow_right (by decide) (by omega)))

private lemma unique_ticket {k : ℕ} {s : Level k} {a : Label k} {g g' : Shift k} {n n' : ℕ}
    (hn : Allowed s a g n) (hn' : Allowed s a g' n') (e : ticket g n = ticket g' n') : n = n' := by
  have eg : g = g' := congrArg Prod.fst e
  subst g'
  have ed (i : ℕ) (hi : i < k) : digit n i = digit n' i := by
    have eq : digit n i / m i % 2 ^ (350 * k) = digit n' i / m i % 2 ^ (350 * k) :=
      congrArg (fun p : Ticket k => (p.2.2 ⟨i, hi⟩).val) e
    rw [Nat.mod_eq_of_lt (div_bound hi), Nat.mod_eq_of_lt (div_bound hi)] at eq
    have er : digit n i % m i = digit n' i % m i := (ZMod.natCast_eq_natCast_iff _ _ _).mp
      ((hn.2 i hi).cast.trans (hn'.2 i hi).cast.symm)
    exact (Nat.mod_add_div (digit n i) (m i)).symm.trans (by rw [er, eq, Nat.mod_add_div])
  have low (j : ℕ) (hj : j ≤ k) : n % B j = n' % B j := by
    induction j with
    | zero => simp [B, Nat.mod_one]
    | succ j ih => rw [decompose, decompose n', ih (by omega), ed j hj]
  have high (v : ℕ) (hv : v < 4 * B (k + 1)) : v / B k < 4 * base k := by
    rw [Nat.div_lt_iff_lt_mul (B_pos k), mul_assoc, mul_comm (base k), ← B_succ]
    exact hv
  have et : n / B k % (4 * base k) = n' / B k % (4 * base k) :=
    congrArg (fun p : Ticket k => p.2.1.val) e
  rw [Nat.mod_eq_of_lt (high n hn.1), Nat.mod_eq_of_lt (high n' hn'.1)] at et
  exact (Nat.mod_add_div n (B k)).symm.trans (by rw [low k le_rfl, et, Nat.mod_add_div])

private lemma lift_target {k n : ℕ} (s : Level k) (lo : 4 * B k ≤ n) (hi : n < 4 * B (k + 1)) :
    ∃ (g : Shift k) (v : G k), v ∈ heavy s.pool ∧ ∀ t, total s.pool t = v →
      ∃ f : Fin 3 → ℕ, (∀ r, Allowed s (atRole t r) g (f r)) ∧ f 0 + f 1 + f 2 = n := by
  obtain ⟨z, u, ez, hu⟩ := prefix_full k n
  obtain ⟨g, hg⟩ := s.cover (fun i => u i)
  refine ⟨g, _, hg, fun t ht => ?_⟩
  have es (i : ℕ) (h : i < k) : signal s (atRole t 0) g i + signal s (atRole t 1) g i +
      signal s (atRole t 2) g i = u i := by
    have e := congrFun (eq_sub_iff_add_eq.mp ht) ⟨i, h⟩
    simp only [total, vec, Pi.add_apply] at e
    simpa [signal, offset, atRole, h, add_assoc, add_left_comm, add_comm] using e
  obtain ⟨x, y, w, hx, hy, hw, px, py, pw, e⟩ := hu (code k g 0) (code k g 1) (code k g 2)
    _ _ _ es
  obtain ⟨v, hv⟩ := (Nat.modEq_iff_dvd' (show z ≤ n by omega)).mp ez
  have sum : x + B k * v + y + w = n := by omega
  refine ⟨![x + B k * v, y, w], ?_, sum⟩
  intro r
  fin_cases r
  · refine ⟨show x + B k * v < 4 * B (k + 1) by omega, fun i h => ?_⟩
    change Valid i (0, code k g 0) (signal s (atRole t 0) g i) (digit (x + B k * v) i)
    rw [digit_extend h]
    exact px i h
  · exact ⟨show y < 4 * B (k + 1) by omega, py⟩
  · exact ⟨show w < 4 * B (k + 1) by omega, pw⟩

private def Pick {k : ℕ} (s : Level k) (f : Label k → Ticket k) (a : Label k) (n : ℕ) :=
  ∃ g, Allowed s a g n ∧ ticket g n = f a

private abbrev Target (k : ℕ) := ↥(Ico (4 * B k) (4 * B (k + 1)))

private lemma target_card {k : ℕ} (h : Large k) : card (Target k) < 2 ^ (2 ^ k) := by
  have hk := h.big
  have he := h.exp
  rw [Fintype.card_coe, Nat.card_Ico]
  refine (Nat.sub_le _ _).trans_lt ((Nat.mul_le_mul_left 4 (B_le _)).trans_lt ?_)
  rw [show 4 = 2 ^ 2 by decide, ← pow_add]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by nlinarith)

private lemma attempts {k : ℕ} (h : Large k) (s : Level k) (n : Target k) :
    ∃ (slot : Trial k × Fin 3 → Label k) (win : Trial k → Fin 3 → Ticket k),
      Function.Injective slot ∧ ∀ j (f : Label k → Ticket k), (fun r => f (slot (j, r))) = win j →
        ∃ x y z, Pick s f (slot (j, 0)) x ∧ Pick s f (slot (j, 1)) y ∧
          Pick s f (slot (j, 2)) z ∧ x + y + z = n.val := by
  obtain ⟨g, v, hv, hrep⟩ := lift_target s (mem_Ico.mp n.property).1 (mem_Ico.mp n.property).2
  obtain ⟨t, ht⟩ := Function.Embedding.exists_of_card_le_finset (mem_filter.mp hv).2
  have et (j : Trial k) := (mem_filter.mp (ht (Set.mem_range_self j))).2
  choose u hu using fun j => hrep _ (et j)
  refine ⟨fun p => atRole (t p.1) p.2, fun j r => ticket g (u j r), ?_, fun j f e => ?_⟩
  · rintro ⟨j, r⟩ ⟨l, r'⟩ e
    have er : r = r' := congrArg Prod.fst e
    subst r'
    have eq : t j r = t l r := congrArg Prod.snd e
    exact Prod.ext (t.injective (fiber_disjoint h s.pool ((et j).trans (et l).symm) eq)) rfl
  · have pick (r : Fin 3) : Pick s f (atRole (t j) r) (u j r) :=
      ⟨g, (hu j).1 r, (congrFun e r).symm⟩
    exact ⟨_, _, _, pick 0, pick 1, pick 2, (hu j).2⟩

private structure Stage (k : ℕ) extends Level k where
  assign : Label k → Ticket k
  complete : ∀ n : Target k, ∃ a b c x y z, Pick toLevel assign a x ∧ Pick toLevel assign b y ∧
    Pick toLevel assign c z ∧ x + y + z = n.val

private lemma stage_exists {k : ℕ} (h : Large k) : Nonempty (Stage k) := by
  classical
  obtain ⟨pool⟩ := pool_exists h
  obtain ⟨d, hd⟩ := translates h pool
  let s := Level.mk pool d hd
  choose slot win hw using attempts h s
  let : Nonempty (Ticket k) := ⟨ticket ⟨0, by positivity⟩ 0⟩
  obtain ⟨f, hf⟩ := hit (2 ^ (1800 * k ^ 2)) (2 ^ k) (target_card h)
    (show card (Trial k) = _ by rw [Fintype.card_fin, pow_add]) slot (fun n => (hw n).1)
    (fun n j => {win n j}) 1 (fun _ _ => card_singleton _) Fintype.card_pos
    (by rw [mul_one]; exact ticket_card h)
  refine ⟨s, f, fun n => ?_⟩
  obtain ⟨j, hj⟩ := hf n
  exact ⟨_, _, _, (hw n).2 j f (mem_singleton.mp hj)⟩

/-! ## Comparing words from different levels -/

private def stage (k : ℕ) (h : Large k) := Classical.choice (stage_exists h)

private structure Entry where
  k : ℕ
  h : Large k
  a : Label k
  g : Shift k
  n : ℕ
  ok : Allowed (stage k h).toLevel a g n
  chosen : ticket g n = (stage k h).assign a

namespace Entry

private def p (x : Entry) := (stage x.k x.h).pool.p x.a
private def num (x : Entry) := code x.k x.g x.a.1
private def off (x : Entry) := offset (stage x.k x.h).toLevel x.g x.a.1

private lemma prime (x : Entry) : x.p.Prime := (stage x.k x.h).pool.prime _
private lemma upper (x : Entry) : x.p ≤ P x.k := (stage x.k x.h).pool.hi _
private lemma power_p (x : Entry) {i : ℕ} (hi : i < x.k) : power i (coord x.p i) = x.p :=
  power_coord x.h (stage x.k x.h).pool x.a hi

private lemma increasing {x y : Entry} (e : x.k < y.k) : x.p < y.p := by
  refine x.upper.trans_lt (lt_of_lt_of_le ?_ ((stage y.k y.h).pool.lo y.a))
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  have := Nat.pow_le_pow_left e 2
  have : 21000 * x.k ^ 2 + y.k < 21000 * y.k ^ 2 := by nlinarith
  omega

private lemma same {x y : Entry} (e : x.p = y.p) : x.n = y.n := by
  have ek : x.k = y.k := le_antisymm (le_of_not_gt fun h => (increasing h).ne e.symm)
    (le_of_not_gt fun h => (increasing h).ne e)
  rcases x with ⟨k, h, a, g, n, hx, ex⟩
  rcases y with ⟨l, h', a', g', n', hy, ey⟩
  change k = l at ek
  subst l
  have ea : a = a' := (stage k h).pool.p.injective e
  subst a'
  exact unique_ticket hx hy (ex.trans ey.symm)

private lemma num_pos (x : Entry) : 0 < x.num := by unfold num code; positivity

private lemma num_strict {x y : Entry} (h : x.k < y.k) : x.num < y.num := by
  have : 2 ^ (5 * x.k + 1) ≤ 2 ^ (5 * y.k) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at this
  unfold num code
  have := x.g.isLt
  have := x.a.1.isLt
  omega

private lemma aligned {x y : Entry} (h : x.num = y.num) : x.k = y.k ∧ x.off = y.off := by
  have ek : x.k = y.k := le_antisymm (le_of_not_gt fun e => (num_strict e).ne h.symm)
    (le_of_not_gt fun e => (num_strict e).ne h)
  refine ⟨ek, ?_⟩
  rcases x with ⟨k, hx, a, g, n, px, ex⟩
  rcases y with ⟨l, hy, b, j, m', py, ey⟩
  change k = l at ek
  subst l
  change code k g a.1 = code k j b.1 at h
  unfold code at h
  have er : a.1 = b.1 := Fin.ext (by omega)
  have eg : g = j := Fin.ext (by omega)
  change offset (stage k hx).toLevel g a.1 = offset (stage k hx).toLevel j b.1
  rw [eg, er]

private def clean (x : Entry) (i : ℕ) := i < x.k ∨ x.k + 2 ≤ i

private def visible (x : Entry) (i : ℕ) : Mark :=
  if i < x.k then mark x.k x.g x.a.1 else (3, 0)

private def read (x : Entry) (i : ℕ) : ZMod (m i) :=
  if i < x.k then coord x.p i + x.off i else 0

private lemma visible_bound {x : Entry} {i : ℕ} (h : x.k ≤ 4 * (i + 1)) :
    2 * (x.visible i).2 ^ 2 < size i := by
  unfold visible
  split
  · change 2 * x.num ^ 2 < size i
    have e : x.num < 2 ^ (5 * x.k + 3) := by
      rw [pow_add]
      unfold num code
      have := x.a.1.isLt
      have := x.g.isLt
      omega
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left e.le 2)) ?_
    rw [← pow_mul, ← pow_succ']
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  · exact size_pos i

private lemma visible_eq {x y : Entry} {i : ℕ} (h : i < x.k ∨ i < y.k)
    (e : (x.visible i).2 = (y.visible i).2) : x.num = y.num := by
  change (if i < x.k then mark x.k x.g x.a.1 else (3, 0) : Mark).2 =
    (if i < y.k then mark y.k y.g y.a.1 else (3, 0) : Mark).2 at e
  have hx := x.num_pos
  have hy := y.num_pos
  split_ifs at e
  · exact e
  · exact (hx.ne' e).elim
  · exact (hy.ne e).elim
  · omega

/-- A terminal part can affect only two blocks. Further up even a pair of such parts
cannot produce a carry into the block being inspected. -/
private lemma clear {x : Entry} {i : ℕ} (h : x.clean i) :
    2 * (x.n % B i) < B i ∧ Valid i (x.visible i) (x.read i) (digit x.n i) := by
  rcases h with h | h
  · rw [visible, read, ite_eq_left h, ite_eq_left h]
    exact ⟨x.ok.2.small h.le, x.ok.2 _ h⟩
  have lt : 2 * x.n < B i := by
    apply lt_of_lt_of_le _ (B_mono.monotone h)
    rw [B_succ (x.k + 1)]
    have := Nat.mul_le_mul_left (B (x.k + 1)) (base_ge (x.k + 1))
    have := x.ok.1
    omega
  have lt' : x.n < B (i + 1) := (show x.n < B i by omega).trans (B_mono (by omega))
  rw [visible, read, ite_eq_right (by omega : ¬i < x.k), ite_eq_right (by omega : ¬i < x.k),
    Nat.mod_eq_of_lt (show x.n < B i by omega), digit, Nat.mod_eq_of_lt lt',
    Nat.div_eq_of_lt (by omega)]
  exact ⟨lt, valid_zero _⟩

private lemma clear_next {x : Entry} {i : ℕ} (h : x.clean i) :
    2 * (x.n % B (i + 1)) < B (i + 1) := by
  rw [decompose, B_succ]
  exact combine_small (clear h).1 (clear h).2.small

private lemma compare {a b c d : Entry} (e : a.n + b.n = c.n + d.n) {i : ℕ}
    (ha : a.clean i) (hb : b.clean i) (hc : c.clean i) (hd : d.clean i) :
    Collision (tags i) (a.visible i) (b.visible i) (c.visible i) (d.visible i) ∧
    a.read i + b.read i = c.read i + d.read i := by
  have sa := clear_next ha
  have sb := clear_next hb
  have sc := clear_next hc
  have sd := clear_next hd
  have h : a.n % B (i + 1) + b.n % B (i + 1) = c.n % B (i + 1) + d.n % B (i + 1) := by
    apply Nat.ModEq.eq_of_lt_of_lt (m := B (i + 1)) _ (by omega) (by omega)
    unfold Nat.ModEq
    rw [← Nat.add_mod, ← Nat.add_mod, e]
  rw [decompose, decompose b.n, decompose c.n, decompose d.n] at h
  exact collide (clear ha).2 (clear hb).2 (clear hc).2 (clear hd).2
    (split_pair (clear ha).1 (clear hb).1 (clear hc).1 (clear hd).1 h).2

private lemma clean_index (a b c d : Entry) : ∃ i : ℕ, i ≤ a.k / 2 ∧ a.k ≤ 4 * (i + 1) ∧
    a.clean i ∧ b.clean i ∧ c.clean i ∧ d.clean i := by
  let guards : Finset ℕ := {a.k, a.k + 1, b.k, b.k + 1, c.k, c.k + 1, d.k, d.k + 1}
  have bound : guards.card ≤ 8 := by
    unfold guards
    iterate 7 refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have hk := a.h.big
  obtain ⟨i, hi, h⟩ := exists_mem_notMem_of_card_lt_card (bound.trans_lt
    (show 8 < #(Icc (a.k / 4) (a.k / 2)) by rw [Nat.card_Icc]; omega))
  rw [mem_Icc] at hi
  simp only [guards, mem_insert, mem_singleton] at h
  exact ⟨i, hi.2, by omega, by unfold clean; omega⟩

/-- When the smaller terms have low levels, the upper part of the word suffices to
recover the largest prime. The comparison starts beyond both terminal parts. -/
private lemma tail_eq {a b c d : Entry} (e : a.n + b.n = c.n + d.n) (ac : a.num = c.num)
    {l : ℕ} (bl : b.k ≤ l) (dl : d.k ≤ l) (small : 5 * l ^ 2 ≤ 3 * a.k ^ 2) : a.n = c.n := by
  obtain ⟨ek, eo⟩ := aligned ac
  have hk := a.h.big
  have lk : l ≤ a.k := by nlinarith
  have strict : 21000 * a.k ^ 2 + 60000 * (l + 2) ^ 2 < 60000 * a.k ^ 2 := by nlinarith
  have gap : l + 2 ≤ a.k := by nlinarith
  have large : P a.k < Q (l + 2) a.k := by
    refine lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) ?_) (Q_lower gap)
    omega
  have congr : a.p ≡ c.p [MOD Q (l + 2) a.k] := by
    apply mod_product
    intro i hi
    obtain ⟨lo, ha⟩ := mem_Ico.mp hi
    have hc := ha.trans_eq ek
    have he := (compare e (Or.inl ha) (Or.inr (by omega)) (Or.inl hc) (Or.inr (by omega))).2
    simp only [read, ite_eq_left ha, ite_eq_left hc, ite_eq_right (show ¬i < b.k by omega),
      ite_eq_right (show ¬i < d.k by omega), add_zero, eo, add_left_inj] at he
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [← a.power_p ha, ← c.power_p hc, he]
  exact same (congr.eq_of_lt_of_lt (a.upper.trans_lt large)
    (c.upper.trans_lt (by rwa [← ek])))

/-- At comparable levels the common initial segment determines the whole product. -/
private lemma product_eq {a b c d : Entry} (e : a.n + b.n = c.n + d.n) (ac : a.num = c.num)
    (bd : b.num = d.num) (ba : b.k ≤ a.k) (big : 3 * a.k ^ 2 < 5 * b.k ^ 2) :
    a.n = c.n ∨ a.n = d.n := by
  obtain ⟨ek, eo⟩ := aligned ac
  obtain ⟨el, ef⟩ := aligned bd
  have large : P a.k * P b.k < Q 0 b.k := by
    rw [P, P, ← pow_add]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) (by simp; nlinarith))
      (Q_lower (Nat.zero_le b.k))
  have congr : a.p * b.p ≡ c.p * d.p [MOD Q 0 b.k] := by
    apply mod_product
    intro i hi
    have hb := (mem_Ico.mp hi).2
    have ha := hb.trans_le ba
    have hc := ha.trans_eq ek
    have hd := hb.trans_eq el
    have he := (compare e (Or.inl ha) (Or.inl hb) (Or.inl hc) (Or.inl hd)).2
    simp only [read, ite_eq_left ha, ite_eq_left hb, ite_eq_left hc, ite_eq_left hd, eo, ef] at he
    rw [add_add_add_comm, add_add_add_comm (coord c.p i), add_left_inj] at he
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, Nat.cast_mul, ← a.power_p ha, ← b.power_p hb, ← c.power_p hc, ← d.power_p hd,
      ← power_add, ← power_add, he]
  have eq := congr.eq_of_lt_of_lt ((Nat.mul_le_mul a.upper b.upper).trans_lt large)
    ((Nat.mul_le_mul c.upper d.upper).trans_lt (by rwa [← ek, ← el]))
  exact (factors a.prime c.prime d.prime eq).imp (fun h => same h.1) (fun h => same h.1)

private lemma matched {a b c d : Entry} (e : a.n + b.n = c.n + d.n) (ba : b.k ≤ a.k)
    {i : ℕ} (hi : i ≤ a.k / 2) (ac : (a.visible i).2 = (c.visible i).2)
    (bd : (b.visible i).2 = (d.visible i).2) : a.n = c.n ∨ a.n = d.n := by
  have hk := a.h.big
  have h := visible_eq (Or.inl (by omega : i < a.k)) ac
  by_cases sm : 5 * (max b.k d.k) ^ 2 ≤ 3 * a.k ^ 2
  · exact Or.inl (tail_eq e h (le_max_left _ _) (le_max_right _ _) sm)
  have active : i < b.k ∨ i < d.k := by
    by_contra! he
    have := Nat.pow_le_pow_left (show 2 * max b.k d.k ≤ a.k by omega) 2
    nlinarith
  have h' := visible_eq active bd
  rw [← (aligned h').1, max_self] at sm
  exact product_eq e h h' ba (not_le.mp sm)

private lemma largest {a b c d : Entry} (e : a.n + b.n = c.n + d.n) (ba : b.k ≤ a.k)
    (ca : c.k ≤ a.k) (da : d.k ≤ a.k) : a.n = c.n ∨ a.n = d.n := by
  obtain ⟨i, hi, h, ha, hb, hc, hd⟩ := clean_index a b c d
  rcases tag_match (compare e ha hb hc hd).1 (visible_bound h) (visible_bound (ba.trans h))
      (visible_bound (ca.trans h)) (visible_bound (da.trans h)) with ⟨ac, bd⟩ | ⟨ad, bc⟩
  · exact matched e ba hi ac bd
  · exact (matched (e.trans (add_comm _ _)) ba hi ad bc).symm

private lemma sidon : (Set.range Entry.n).IsSidon := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ e
  rcases le_total (max c.k d.k) (max a.k b.k) with h | h
  · rcases le_total b.k a.k with h' | h'
    · have := largest e h' (by omega) (by omega); omega
    · have := largest ((add_comm _ _).trans e) h' (by omega) (by omega); omega
  · rcases le_total d.k c.k with h' | h'
    · have := largest e.symm h' (by omega) (by omega); omega
    · have := largest ((add_comm _ _).trans e.symm) h' (by omega) (by omega); omega

end Entry

private lemma selected {k : ℕ} {h : Large k} {a : Label k} {x : ℕ}
    (e : Pick (stage k h).toLevel (stage k h).assign a x) : x ∈ Set.range Entry.n := by
  obtain ⟨g, hg, et⟩ := e
  exact ⟨⟨k, h, a, g, x, hg, et⟩, rfl⟩

private lemma covers : ∀ᶠ n in atTop, ∃ x ∈ Set.range Entry.n, ∃ y ∈ Set.range Entry.n,
    ∃ z ∈ Set.range Entry.n, x + y + z = n := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp eventually_large
  filter_upwards [eventually_ge_atTop (4 * B k₀)] with n hn
  let k := Nat.findGreatest (fun j => 4 * B j ≤ n) n
  have lo : 4 * B k ≤ n := Nat.findGreatest_spec (P := fun j => 4 * B j ≤ n)
    (show k₀ ≤ n by have : k₀ ≤ B k₀ := B_mono.id_le _; omega) hn
  have hi : n < 4 * B (k + 1) := by
    by_contra! he
    have : k + 1 ≤ B (k + 1) := B_mono.id_le _
    exact Nat.findGreatest_is_greatest (P := fun j => 4 * B j ≤ n) (n := n) (k := k + 1)
      (Nat.lt_succ_self k) (by omega) he
  have h : Large k := hk₀ _ (by
    by_contra! lt
    have := B_mono.monotone (show k + 1 ≤ k₀ by omega)
    omega)
  obtain ⟨a, b, c, x, y, z, hx, hy, hz, e⟩ := (stage k h).complete ⟨n, mem_Ico.mpr ⟨lo, hi⟩⟩
  exact ⟨x, selected hx, y, selected hy, z, selected hz, e⟩

end

/--
Resolved true: Pilatte constructed a Sidon set `S ⊆ ℕ` such that every sufficiently large integer is
a sum of three elements of `S` (using Sawin's `𝔽_q[t]` analogue of Montgomery's conjecture);
erdosproblems.com/157 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#157, https://www.erdosproblems.com/157 (status PROVED); resolution: C. Pilatte, A solution to the
Erdős-Sárközy-Sós problem on asymptotic Sidon bases of order 3, Compositio Math. 160 (2024),
1418-1432, abstract (arXiv:2303.09659): there is a Sidon set S ⊆ ℕ that is an asymptotic basis of
order 3, https://arxiv.org/abs/2303.09659.
-/
public theorem sidonAsymptoticBasisOfOrderThree_holds : sidonAsymptoticBasisOfOrderThree := by
  refine ⟨Set.range Entry.n, Set.infinite_of_not_bddAbove ?_, Entry.sidon, ?_⟩
  · rintro ⟨m, hm⟩
    obtain ⟨n, ⟨x, hx, y, hy, z, hz, e⟩, hn⟩ := (covers.and (eventually_gt_atTop (3 * m))).exists
    have h₁ : x ≤ m := hm hx
    have h₂ : y ≤ m := hm hy
    have h₃ : z ≤ m := hm hz
    omega
  · rw [Set.isAsymptoticAddBasisOfOrder_iff_sum, Nat.cofinite_eq_atTop]
    filter_upwards [covers] with n hn
    obtain ⟨x, hx, y, hy, z, hz, e⟩ := hn
    exact ⟨![x, y, z], by intro i; fin_cases i <;> assumption,
      by simpa [Fin.sum_univ_three] using e⟩

end MathlibExt.NumberTheory.SidonAsymptoticBasisErdosProblem157Wanted

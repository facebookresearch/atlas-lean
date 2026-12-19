/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Rotate
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraph
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycles of exact covering system digraphs with slope 2

The loops, cyclic vertices, modular orbit cycles, the classification of the cycles with more
than one vertex, and scaling of cycles of `G(2n, 2n - a)` for odd natural numbers `a`.

From a vertex `x` with `0 < x < a`, the only out-neighbour in `[0, a]` is `2x mod a`; outside
`[0, a]` the quantity `|2x - a|` strictly increases along every edge. Hence every cycle with more
than one vertex is the orbit of its first vertex under doubling modulo `a`.

Statements from Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and
Non-Standard Binary Representations of Integers*, INTEGERS 26 (2026), Article A107.
-/

namespace MetaMathlibExt

-- From a vertex in `[0, a)`, the doubling residue is an out-neighbour.
private theorem rep_step (a : ℕ) (ha : 0 < a) (x : ℤ) (hx0 : 0 ≤ x) (hxa : x < a) :
    ecsdAdj ![2, 2] ![0, -(a : ℤ)] x ((2 * x) % a) := by
  have hap : (0 : ℤ) < a := by exact_mod_cast ha
  have h0 := Int.emod_nonneg (2 * x) (ne_of_gt hap)
  have h1 := Int.emod_lt_of_pos (2 * x) hap
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp (Int.mod_modEq (2 * x) (a : ℤ))
  generalize (2 * x) % (a : ℤ) = r at h0 h1 ht ⊢
  have hlo : 0 ≤ t := by
    by_contra h
    have h' : (a : ℤ) * t ≤ (a : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (le_of_lt hap)
    linarith
  have hhi : t ≤ 1 := by
    by_contra h
    have h' : (a : ℤ) * 2 ≤ (a : ℤ) * t :=
      mul_le_mul_of_nonneg_left (by omega) (le_of_lt hap)
    linarith
  rw [ecsdAdj_two]
  have ht' : t = 0 ∨ t = 1 := by omega
  rcases ht' with rfl | rfl
  · left
    omega
  · right
    omega

private theorem two_order_pos (a : ℕ) (ha : Odd a) : 0 < orderOf (2 : ZMod a) := by
  have : NeZero a := ⟨ne_of_gt ha.pos⟩
  have hunit : IsUnit (2 : ZMod a) :=
    (ZMod.isUnit_iff_coprime 2 a).mpr (Nat.coprime_two_left.mpr ha)
  exact hunit.isOfFinOrder.orderOf_pos

private theorem orbit_step (a : ℕ) (b : ℤ) (k : ℕ) :
    (b * 2 ^ (k + 1)) % (a : ℤ) = (2 * ((b * 2 ^ k) % a)) % a := by
  have h := ((Int.mod_modEq (b * 2 ^ k) a).mul_left 2).symm
  have e : b * 2 ^ (k + 1) = 2 * (b * 2 ^ k) := by ring
  rw [e]
  exact h

private theorem orbit_edge (a : ℕ) (ha : 0 < a) (b : ℤ) (k : ℕ) :
    ecsdAdj ![2, 2] ![0, -(a : ℤ)] ((b * 2 ^ k) % a) ((b * 2 ^ (k + 1)) % a) := by
  have hap : (0 : ℤ) < a := by exact_mod_cast ha
  rw [orbit_step]
  exact rep_step a ha _ (Int.emod_nonneg _ (ne_of_gt hap)) (Int.emod_lt_of_pos _ hap)

private theorem outside_edge (a : ℕ) (m n : ℤ)
    (he : ecsdAdj ![2, 2] ![0, -(a : ℤ)] m n)
    (hm : (a : ℤ) < |2 * m - a|) : |2 * m - a| < |2 * n - a| := by
  rw [ecsdAdj_two] at he
  rcases he with he | he <;>
    rcases le_total 0 (2 * m - a) with h | h <;>
    rcases le_total 0 (2 * n - a) with h' | h' <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h, h']
      at hm ⊢ <;> omega

private theorem cyclic_bounds (a : ℕ) (m : ℤ)
    (h : Relation.TransGen (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) m m) :
    0 ≤ m ∧ m ≤ a := by
  by_contra hn
  have hm : (a : ℤ) < |2 * m - a| := by
    rcases le_total 0 (2 * m - a) with hh | hh <;>
      simp only [abs_of_nonneg, abs_of_nonpos, hh] <;> omega
  have hg : ∀ {x y : ℤ},
      Relation.TransGen (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) x y →
      (a : ℤ) < |2 * x - a| → |2 * x - a| < |2 * y - a| := by
    intro x y hxy
    induction hxy with
    | single he => exact outside_edge a _ _ he
    | tail hxy he ih =>
      intro hx
      have hi := ih hx
      exact hi.trans (outside_edge a _ _ he (hx.trans hi))
  exact (lt_irrefl _) (hg h hm)

private theorem orbit_walk (R : ℤ → ℤ → Prop) (f : ℕ → ℤ)
    (he : ∀ k, R (f k) (f (k + 1))) (n : ℕ) (hn : 0 < n) :
    Relation.TransGen R (f 0) (f n) := by
  have h : ∀ k, Relation.ReflTransGen R (f 0) (f k) := by
    intro k
    induction k with
    | zero => exact .refl
    | succ k ih => exact ih.tail (he k)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
  exact Relation.TransGen.tail' (h k) (he k)

private theorem orbit_period (a : ℕ) (b : ℤ) :
    b * 2 ^ orderOf (2 : ZMod (a / Int.gcd a b)) ≡ b [ZMOD a] := by
  have hp : (2 : ℤ) ^ orderOf (2 : ZMod (a / Int.gcd a b)) ≡
      1 [ZMOD (a / Int.gcd a b : ℕ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simp
  have h := (hp.mul_left (b / (Int.gcd a b : ℤ))).mul_left' (c := (Int.gcd a b : ℤ))
  rw [Int.natCast_ediv, Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)] at h
  simpa only [← mul_assoc, Int.mul_ediv_cancel' (Int.gcd_dvd_right a b), mul_one] using h

private theorem orbit_inj (a : ℕ) (ha : 0 < a) (b : ℤ) :
    Set.InjOn (fun k : ℕ => (b * 2 ^ k) % (a : ℤ))
      (Set.Iio (orderOf (2 : ZMod (a / Int.gcd a b)))) := by
  intro i hi j hj hij
  have hc : b * 2 ^ i ≡ b * 2 ^ j [ZMOD a] := hij
  have hp := hc.cancel_left_div_gcd (by exact_mod_cast ha)
  rw [← Int.natCast_ediv] at hp
  apply pow_injOn_Iio_orderOf hi hj (x := (2 : ZMod (a / Int.gcd a b)))
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hp
  simpa using he

private theorem cycle_of_orbit (R : ℤ → ℤ → Prop) (f : ℕ → ℤ) (n : ℕ)
    (hn : 0 < n) (hp : f n = f 0) (hi : Set.InjOn f (Set.Iio n))
    (he : ∀ k, R (f k) (f (k + 1))) : IsDigraphCycle R ((List.range n).map f) := by
  have hinj : ∀ i ∈ List.range n, ∀ j ∈ List.range n, f i = f j → i = j := by
    intro i hi' j hj' hij
    exact hi (List.mem_range.mp hi') (List.mem_range.mp hj') hij
  refine (isDigraphCycle_map_iff R f _ hinj).mpr ⟨by simpa using ne_of_gt hn, List.nodup_range, ?_⟩
  rw [← List.isChain_map, List.map_append, List.map_take]
  have hchain : ((List.range (n + 1)).map f).IsChain R := by
    rw [List.isChain_map, List.isChain_range_succ]
    intro k _
    exact he k
  have htake : ((List.range n).map f).take 1 = [f 0] := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
    simp [List.range_succ_eq_map]
  simpa only [List.range_succ, List.map_append, List.map_singleton, hp, htake] using hchain

private theorem orbit_cycle (a : ℕ) (ha : Odd a) (b : ℤ) :
    IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a : ℤ)])
      ((List.range (orderOf (2 : ZMod (a / Int.gcd a b)))).map
        fun k => (b * 2 ^ k) % (a : ℤ)) := by
  have hg : Int.gcd a b ∣ a := by exact_mod_cast Int.gcd_dvd_left a b
  have hq : Odd (a / Int.gcd a b) := ha.of_dvd_nat (Nat.div_dvd_of_dvd hg)
  apply cycle_of_orbit _ _ _ (two_order_pos _ hq)
  · simpa using (orbit_period a b).eq
  · exact orbit_inj a ha.pos b
  · exact orbit_edge a ha.pos b

private theorem cyclic_iff (a : ℕ) (ha : Odd a) (m : ℤ) :
    Relation.TransGen (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) m m ↔ 0 ≤ m ∧ m ≤ a := by
  refine ⟨cyclic_bounds a m, ?_⟩
  rintro ⟨hl, hu⟩
  by_cases h0 : m = 0
  · subst h0
    exact Relation.TransGen.single ((ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by omega)))
  by_cases ha' : m = a
  · subst ha'
    exact Relation.TransGen.single ((ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by omega)))
  have hlt : m < a := lt_of_le_of_ne hu ha'
  have hp : (m * 2 ^ orderOf (2 : ZMod a)) % (a : ℤ) = m := by
    have h1 : (2 : ℤ) ^ orderOf (2 : ZMod a) ≡ 1 [ZMOD a] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
      simp
    have h2 := h1.mul_left m
    rw [mul_one] at h2
    rw [h2.eq, Int.emod_eq_of_lt hl hlt]
  have h := orbit_walk (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) (fun k => (m * 2 ^ k) % (a : ℤ))
    (orbit_edge a ha.pos m) _ (two_order_pos a ha)
  simpa only [hp, pow_zero, mul_one, Int.emod_eq_of_lt hl hlt] using h

-- Along a chain of edges, `|2x - a|` keeps increasing once it exceeds `a`.
private theorem chain_pot (a : ℕ) : ∀ (l : List ℤ) (x z : ℤ),
    (x :: (l ++ [z])).IsChain (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) →
    (a : ℤ) < |2 * x - a| → |2 * x - a| < |2 * z - a| := by
  intro l
  induction l with
  | nil =>
    intro x z h hx
    have hxz : ecsdAdj ![2, 2] ![0, -(a : ℤ)] x z := by simpa using h
    exact outside_edge a x z hxz hx
  | cons y l ih =>
    intro x z h hx
    rw [List.cons_append, List.isChain_cons_cons] at h
    have h1 := outside_edge a x y h.1 hx
    exact h1.trans (ih y z h.2 (hx.trans h1))

-- A chain ending in `[0, a]` starts in `[0, a]`.
private theorem inside_of_chain (a : ℕ) (l : List ℤ) (y z : ℤ)
    (h : (y :: (l ++ [z])).IsChain (ecsdAdj ![2, 2] ![0, -(a : ℤ)]))
    (hz0 : 0 ≤ z) (hza : z ≤ a) : 0 ≤ y ∧ y ≤ a := by
  by_contra hn
  have hy : (a : ℤ) < |2 * y - a| := by
    rcases le_total 0 (2 * y - a) with hh | hh <;>
      simp only [abs_of_nonneg, abs_of_nonpos, hh] <;> omega
  have hz := chain_pot a l y z h hy
  rcases le_total 0 (2 * z - a) with hh | hh <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hh] at hz <;> omega

-- From `0 < x < a`, the only out-neighbour in `[0, a]` is the doubling residue.
private theorem forced_step (a : ℕ) (ha : Odd a) (x y : ℤ) (hx0 : 0 < x) (hxa : x < a)
    (hy0 : 0 ≤ y) (hya : y ≤ a) (h : ecsdAdj ![2, 2] ![0, -(a : ℤ)] x y) :
    0 < y ∧ y < a ∧ y = (x * 2) % (a : ℤ) := by
  have hodd : (a : ℤ) % 2 = 1 := by
    rw [← Int.odd_iff]
    exact_mod_cast ha
  rw [ecsdAdj_two] at h
  have hlt : y < a := by rcases h with h | h <;> omega
  have hpos : 0 < y := by rcases h with h | h <;> omega
  refine ⟨hpos, hlt, ?_⟩
  have hc : x * 2 ≡ y [ZMOD a] := by
    rw [Int.modEq_iff_dvd]
    rcases h with h | h
    · exact ⟨0, by omega⟩
    · exact ⟨-1, by omega⟩
  rw [hc.eq, Int.emod_eq_of_lt hy0 hlt]

private theorem shift_mod (a : ℕ) (x y : ℤ) (hyx : y = (x * 2) % (a : ℤ)) (k : ℕ) :
    (y * 2 ^ k) % (a : ℤ) = (x * 2 ^ (k + 1)) % a := by
  have h := (Int.mod_modEq (x * 2) a).mul_right (2 ^ k)
  have e : x * 2 * 2 ^ k = x * 2 ^ (k + 1) := by ring
  rw [hyx, ← e]
  exact h

-- A chain from `x` with `0 < x < a` to a vertex `z` in `[0, a]` is the doubling orbit of `x`.
private theorem chain_orbit (a : ℕ) (ha : Odd a) : ∀ (l : List ℤ) (x z : ℤ),
    (x :: (l ++ [z])).IsChain (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) →
    0 < x → x < a → 0 ≤ z → z ≤ a →
    x :: l = (List.range (l.length + 1)).map (fun k => (x * 2 ^ k) % (a : ℤ)) ∧
      z = (x * 2 ^ (l.length + 1)) % (a : ℤ) := by
  intro l
  induction l with
  | nil =>
    intro x z h hx0 hxa hz0 hza
    have hxz : ecsdAdj ![2, 2] ![0, -(a : ℤ)] x z := by simpa using h
    obtain ⟨_, _, hz⟩ := forced_step a ha x z hx0 hxa hz0 hza hxz
    refine ⟨?_, by simpa using hz⟩
    simp [Int.emod_eq_of_lt (le_of_lt hx0) hxa]
  | cons y l ih =>
    intro x z h hx0 hxa hz0 hza
    rw [List.cons_append, List.isChain_cons_cons] at h
    have hy := inside_of_chain a l y z h.2 hz0 hza
    obtain ⟨hy0, hya, hyx⟩ := forced_step a ha x y hx0 hxa hy.1 hy.2 h.1
    obtain ⟨ih1, ih2⟩ := ih y z h.2 hy0 hya hz0 hza
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, ih1]
      congr 1
      · simp [Int.emod_eq_of_lt (le_of_lt hx0) hxa]
      · exact List.map_congr_left (fun k _ => shift_mod a x y hyx k)
    · rw [List.length_cons, ih2, shift_mod a x y hyx]

@[expose] public section

/-- **Cycles of the digraph $G(2n, 2n - a)$.** For an integer $b$ write $G_b$ for the digraph
$G(2n, 2n - b)$ on $\mathbb{Z}$, with an edge $m \to 2m$ and an edge $m \to 2m - b$ for every
integer $m$. Let $a$ be an odd natural number, write $x \bmod a$ for the residue of $x$ in
$\{0, \dots, a - 1\}$, and write $\operatorname{ord}(2, q)$ for the multiplicative order of $2$
modulo $q$. Then (i) $G_a$ has a loop at $m$ if and only if $m = 0$ or $m = a$; (ii) $G_a$ has a
directed walk of positive length from $m$ back to $m$ if and only if $0 \le m \le a$; (iii) the
list $(2^k \bmod a)_{0 \le k < \operatorname{ord}(2, a)}$ is a cycle of $G_a$; for every integer
$b$ with $1 \le b < a$ the list $(b 2^k \bmod a)_{0 \le k < \operatorname{ord}(2, a/\gcd(a, b))}$
is a cycle of $G_a$; and every cycle of $G_a$ with more than one vertex is a rotation of one of
these lists for some integer $b$ with $1 \le b < a$; (iv) for all natural numbers $t$ and $a'$
with $a = t a'$, a list $(c_1, \dots, c_s)$ of integers is a cycle of $G_{a'}$ if and only if
$(t c_1, \dots, t c_s)$ is a cycle of $G_a$.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 6
(`integers-2026-A107-thm-6`). -/
public theorem ecsd_two_two_sub_cycles (a : ℕ) (ha : Odd a) :
    (∀ m : ℤ, ecsdAdj ![2, 2] ![0, -(a : ℤ)] m m ↔ m = 0 ∨ m = a) ∧
    (∀ m : ℤ, Relation.TransGen (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) m m ↔ 0 ≤ m ∧ m ≤ a) ∧
    IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a : ℤ)])
      ((List.range (orderOf (2 : ZMod a))).map fun k => (2 : ℤ) ^ k % a) ∧
    (∀ b : ℤ, 1 ≤ b → b < a → IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a : ℤ)])
      ((List.range (orderOf (2 : ZMod (a / Int.gcd a b)))).map fun k => (b * 2 ^ k) % a)) ∧
    (∀ c : List ℤ, IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) c → 1 < c.length →
      ∃ b : ℤ, 1 ≤ b ∧ b < a ∧ c ~r
        (List.range (orderOf (2 : ZMod (a / Int.gcd a b)))).map fun k => (b * 2 ^ k) % a) ∧
    ∀ a' t : ℕ, a = t * a' → ∀ c : List ℤ,
      (IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a' : ℤ)]) c ↔
        IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) (c.map ((t : ℤ) * ·))) := by
  refine ⟨?_, cyclic_iff a ha, ?_, fun b _ _ => orbit_cycle a ha b, ?_, ?_⟩
  · intro m
    rw [ecsdAdj_two]
    omega
  · have h := orbit_cycle a ha 1
    rw [Int.gcd_one_right, Nat.div_one] at h
    simpa using h
  · intro c hc hlen
    rcases c with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
    · simp at hlen
    · simp at hlen
    obtain ⟨_, hnd, hch⟩ := hc
    have hap : (0 : ℤ) < a := by exact_mod_cast ha.pos
    have hch' : (c0 :: ((c1 :: rest) ++ [c0])).IsChain (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) := by
      simpa using hch
    have hpot : ¬ (a : ℤ) < |2 * c0 - a| :=
      fun hx => lt_irrefl _ (chain_pot a (c1 :: rest) c0 c0 hch' hx)
    have hc0 : 0 ≤ c0 ∧ c0 ≤ a := by
      rcases le_total 0 (2 * c0 - a) with hh | hh <;>
        simp only [abs_of_nonneg, abs_of_nonpos, hh] at hpot <;> omega
    have hch2 := hch'
    rw [List.cons_append, List.isChain_cons_cons] at hch2
    have hc1 := inside_of_chain a rest c1 c0 hch2.2 hc0.1 hc0.2
    have hne : c0 ≠ c1 := by
      rintro rfl
      simp at hnd
    have hr := hch2.1
    rw [ecsdAdj_two] at hr
    have hc0pos : 0 < c0 := by omega
    have hc0lt : c0 < a := by omega
    obtain ⟨hl, hz⟩ := chain_orbit a ha (c1 :: rest) c0 c0 hch' hc0pos hc0lt hc0.1 hc0.2
    have hmod : c0 * 2 ^ ((c1 :: rest).length + 1) ≡ c0 * 1 [ZMOD a] := by
      change (c0 * 2 ^ ((c1 :: rest).length + 1)) % (a : ℤ) = (c0 * 1) % a
      rw [mul_one, ← hz, Int.emod_eq_of_lt hc0.1 hc0lt]
    have hp := hmod.cancel_left_div_gcd hap
    rw [← Int.natCast_ediv] at hp
    have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hp
    have hpow : (2 : ZMod (a / Int.gcd a c0)) ^ ((c1 :: rest).length + 1) = 1 := by
      simpa using he
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    have hge : orderOf (2 : ZMod (a / Int.gcd a c0)) ≤ (c1 :: rest).length + 1 :=
      Nat.le_of_dvd (Nat.succ_pos _) hdvd
    have hle : (c1 :: rest).length + 1 ≤ orderOf (2 : ZMod (a / Int.gcd a c0)) := by
      by_contra hnle
      have hlt : orderOf (2 : ZMod (a / Int.gcd a c0)) < (c1 :: rest).length + 1 := by omega
      have hnd' := hl ▸ hnd
      have hg : Int.gcd a c0 ∣ a := by exact_mod_cast Int.gcd_dvd_left a c0
      have hq : Odd (a / Int.gcd a c0) := ha.of_dvd_nat (Nat.div_dvd_of_dvd hg)
      have hord := two_order_pos _ hq
      have hfeq : (fun k => (c0 * 2 ^ k) % (a : ℤ)) (orderOf (2 : ZMod (a / Int.gcd a c0))) =
          (fun k => (c0 * 2 ^ k) % (a : ℤ)) 0 := by
        simpa using (orbit_period a c0).eq
      have h0 := List.inj_on_of_nodup_map hnd' (List.mem_range.mpr hlt)
        (List.mem_range.mpr (Nat.succ_pos _)) hfeq
      omega
    refine ⟨c0, by omega, hc0lt, ?_⟩
    rw [hl, le_antisymm hle hge]
  · intro a' t hat c
    have ht : t ≠ 0 := fun h => ha.pos.ne' (by simpa [h] using hat)
    have h := ecsd_cycle_map_mul_iff 2 2 (-(a' : ℤ)) t (by exact_mod_cast ht) c
    have e : (t : ℤ) * -(a' : ℤ) = -(a : ℤ) := by
      rw [hat, Nat.cast_mul]
      ring
    rw [e] at h
    exact h

end

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.GroupTheory.OrderOfElement
import MathlibExt.Combinatorics.Additive.WeightedCubePebbling
import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Lemke–Kleitman theorem

Every sequence of `n` elements of `ℤ/nℤ` has a nonempty zero-sum subsequence with cross number at
most one (`ZMod.exists_zero_sum_cross_number_le_one`): a set `S` of indices with
`∑_{i ∈ S} gᵢ = 0` and `∑_{i ∈ S} gcd(gᵢ, n) ≤ n`. This is the theorem of Lemke and Kleitman.

The proof is Chung's pebbling proof, with the bookkeeping of Clarke, Hochberg and Hurlbert, run
through the payload form of Chung's weighted cube theorem
(`WeightedCubePebbling.hasGoodPayloads_top_of_prod_le_size`). Let `p₁ ≤ ⋯ ≤ p_r` be the prime
factors of `n` with multiplicity, the weights of the cube, so that `p₁ ⋯ p_r = n`. The label of a
vertex is the product of the primes on its `true` coordinates. Payloads are multisets of indices,
and a payload is good (well placed) at a vertex if it is nonempty, the sum of its values is
divisible by the label and its gcd cost is at most the label. Each `gᵢ` gives the payload `{i}`,
good at a vertex labelled `gcd(gᵢ, n)`. Admissibility: `p` payloads good at a vertex of label `d`,
along a coordinate of weight `p`, have sums whose quotients by `d` contain a nonempty consecutive
block with sum divisible by `p` (the consecutive zero-sum constant of `ℤ/pℤ`); the union of that
block is good at the vertex of label `p d`. The theorem then gives a payload good at the top
vertex, of label `n`, that is at most `{0, …, n - 1}`; it is the required set.

## References

* P. Lemke and D. Kleitman, *An addition theorem on the integers modulo n*, J. Number Theory 31
  (1989), 335–345, Theorem 1.
* F. R. K. Chung, *Pebbling in hypercubes*, SIAM J. Discrete Math. 2 (1989), 467–472, Theorem 6.
* T. Clarke, R. Hochberg and G. Hurlbert, *Pebbling in diameter two graphs and products of
  paths*, J. Graph Theory 25 (1997), 119–128, Section 3 (Claims 3.3, 3.4, 3.6 and
  Lemma 3.5).
-/

namespace MetaMathlibExt

open WeightedCubePebbling

section Translation

variable {n : ℕ} (g : Fin n → ZMod n)

/-- The product of the weights on the coordinates set to `true`. -/
private def label : (ws : List ℕ) → Vertex ws → ℕ
  | [], _ => 1
  | k :: ws, x =>
    let y : Bool × Vertex ws := x
    (if y.1 then k else 1) * label ws y.2

private lemma label_top : ∀ ws : List ℕ, label ws (top ws) = ws.prod
  | [] => rfl
  | k :: ws => by
    change (if true then k else 1) * label ws (top ws) = (k :: ws).prod
    rw [label_top ws, List.prod_cons]
    rfl

/-- Every divisor of a product of primes is the label of a vertex. -/
private lemma exists_label : ∀ ws : List ℕ, (∀ p ∈ ws, p.Prime) → ∀ d, d ∣ ws.prod →
    ∃ x : Vertex ws, label ws x = d
  | [], _, d, hd => ⟨(), by simpa [label] using (Nat.dvd_one.mp hd).symm⟩
  | k :: ws, hp, d, hd => by
    have hk : k.Prime := hp k List.mem_cons_self
    have hp' : ∀ p ∈ ws, p.Prime := fun p hp'' => hp p (List.mem_cons_of_mem k hp'')
    rw [List.prod_cons] at hd
    by_cases hkd : k ∣ d
    · obtain ⟨d', rfl⟩ := hkd
      obtain ⟨x, hx⟩ := exists_label ws hp' d'
        (Nat.dvd_of_mul_dvd_mul_left hk.pos hd)
      refine ⟨((true, x) : Bool × Vertex ws), ?_⟩
      change k * label ws x = k * d'
      rw [hx]
    · have hcop : Nat.Coprime d k := (Nat.coprime_comm.mp ((hk.coprime_iff_not_dvd).mpr hkd))
      obtain ⟨x, hx⟩ := exists_label ws hp' d (hcop.dvd_of_dvd_mul_left hd)
      refine ⟨((false, x) : Bool × Vertex ws), ?_⟩
      change 1 * label ws x = d
      rw [hx, one_mul]

/-- Additive weight of a payload: the sum of `f i` over its indices. -/
private def wt (f : Fin n → ℕ) : Multiset (Fin n) →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)

/-- Clarke–Hochberg–Hurlbert's well-placed pebbles, as payloads: a payload `b` is good at `x`
(with an extra factor `c`) if it is nonempty, its value is divisible by `c` times the label of
`x`, and its gcd cost is at most that number. -/
private def good (c : ℕ) (ws : List ℕ) (x : Vertex ws) (b : Multiset (Fin n)) : Prop :=
  b ≠ 0 ∧ c * label ws x ∣ wt (fun i => (g i).val) b ∧
    wt (fun i => Nat.gcd (g i).val n) b ≤ c * label ws x

private lemma wt_singleton (f : Fin n → ℕ) (i : Fin n) : wt f {i} = f i := by
  simp [wt]

/-- Clarke–Hochberg–Hurlbert, Claims 3.4 and 3.6: `k` good payloads at a vertex with the next
coordinate `false` contain a nonempty group whose union is good after that coordinate is set to
`true`. The group is a consecutive block found with the consecutive zero-sum constant of
`ℤ/kℤ` (their Lemma 3.5). -/
private lemma adm_good : ∀ (ws : List ℕ), (∀ p ∈ ws, 0 < p) → ∀ c, Adm ws (good g c ws)
  | [], _, _ => trivial
  | k :: ws, hpos, c => by
    have hk : 0 < k := hpos k List.mem_cons_self
    have hpos' : ∀ p ∈ ws, 0 < p := fun p hp => hpos p (List.mem_cons_of_mem k hp)
    have hlo : (fun v b => good g c (k :: ws) ((false, v) : Bool × Vertex ws) b) = good g c ws := by
      funext v b
      simp only [good, label, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hhi : (fun v b => good g c (k :: ws) ((true, v) : Bool × Vertex ws) b) =
        good g (c * k) ws := by
      funext v b
      simp only [good, label, ↓reduceIte, mul_assoc]
    refine ⟨fun v S hS hS' => ?_, hlo ▸ adm_good ws hpos' c, hhi ▸ adm_good ws hpos' (c * k)⟩
    have hS'' : ∀ b ∈ S, good g c ws v b := fun b hb => by
      have := hS' b hb
      rw [← hlo] at *
      exact this
    have hhi' : ∀ b, good g (c * k) ws v b → good g c (k :: ws) ((true, v) : Bool × Vertex ws) b :=
      fun b hb => by rw [← hhi] at hb; exact hb
    set d := c * label ws v with hd
    have : NeZero k := ⟨hk.ne'⟩
    have hcard : Fintype.card (ZMod k) = S.toList.length := by
      rw [ZMod.card, Multiset.length_toList, hS]
    let f : Fin (Fintype.card (ZMod k)) → Multiset (Fin n) := fun i =>
      S.toList.get (Fin.cast hcard i)
    have hfmem : ∀ i, f i ∈ S := fun i => Multiset.mem_toList.mp (List.get_mem _ _)
    have hfsum : ∑ i, f i = S.sum := by
      rw [← Multiset.sum_toList]
      conv_rhs => rw [← List.ofFn_get S.toList, List.sum_ofFn]
      exact Fintype.sum_equiv (finCongr hcard) _ _ (fun i => rfl)
    obtain ⟨s, t, hst, a, ha, hsum⟩ := (consecutive_constant_eq_card (ZMod k)).1.2
      fun i => ((wt (fun i => (g i).val) (f i) / d : ℕ) : ZMod k)
    set J := Finset.Icc s t with hJ
    have hsum' : ((∑ i ∈ J, wt (fun i => (g i).val) (f i) / d : ℕ) : ZMod k) = 0 := by
      rw [← hsum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [show a i = 1 from ha i hi, one_zsmul]
    have hkdvd : k ∣ ∑ i ∈ J, wt (fun i => (g i).val) (f i) / d :=
      (ZMod.natCast_eq_zero_iff _ _).mp hsum'
    refine ⟨∑ i ∈ J, f i, hhi' _ ⟨?_, ?_, ?_⟩, ?_⟩
    · intro h0
      have hs : s ∈ J := Finset.left_mem_Icc.mpr hst
      have := (Finset.sum_eq_zero_iff.mp h0) s hs
      exact (hS'' (f s) (hfmem s)).1 this
    · rw [map_sum]
      have : ∑ i ∈ J, wt (fun i => (g i).val) (f i) =
          d * ∑ i ∈ J, wt (fun i => (g i).val) (f i) / d := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ =>
          (Nat.mul_div_cancel' (hS'' (f i) (hfmem i)).2.1).symm
      rw [this, show c * k * label ws v = d * k by rw [hd]; ring]
      exact Nat.mul_dvd_mul_left d hkdvd
    · rw [map_sum]
      calc ∑ i ∈ J, wt (fun i => Nat.gcd (g i).val n) (f i) ≤ ∑ _i ∈ J, d :=
            Finset.sum_le_sum fun i _ => (hS'' (f i) (hfmem i)).2.2
        _ = J.card * d := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ k * d := by
          apply Nat.mul_le_mul_right
          calc J.card ≤ (Finset.univ : Finset (Fin (Fintype.card (ZMod k)))).card :=
                Finset.card_le_univ _
            _ = k := by rw [Finset.card_univ, Fintype.card_fin, ZMod.card]
        _ = c * k * label ws v := by rw [hd]; ring
    · rw [← hfsum]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ J)

end Translation

/-- **Lemke–Kleitman theorem.** For every positive integer $n$, every sequence
$g_1, \dots, g_n$ of $n$ elements of $\mathbb{Z}/n\mathbb{Z}$ has a nonempty zero-sum
subsequence with cross number at most one: there is a nonempty set $S \subseteq \{1, \dots, n\}$
of indices with $\sum_{i \in S} g_i = 0$ and $\sum_{i \in S} 1/\operatorname{ord}(g_i) \le 1$,
where $\operatorname{ord}(g_i)$ is the additive order of $g_i$. The theorem is due to Lemke and
Kleitman and to Chung.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small
Cross Numbers in Abelian Groups*, INTEGERS 24 (2024), Article A93, Theorem 2
(`integers-2024-A93-thm-2`). -/
public theorem ZMod.exists_zero_sum_cross_number_le_one {n : ℕ} (hn : 0 < n)
    (g : Fin n → ZMod n) :
    ∃ s : Finset (Fin n), s.Nonempty ∧ ∑ i ∈ s, g i = 0 ∧
      ∑ i ∈ s, (1 : ℚ) / addOrderOf (g i) ≤ 1 := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  set L := n.primeFactorsList with hL
  have hprime : ∀ p ∈ L, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hprod : L.prod = n := Nat.prod_primeFactorsList hn.ne'
  -- place each `g i` on a vertex labelled `gcd(g i, n)`
  have hplace : ∀ i, ∃ x : Vertex L, label L x = Nat.gcd (g i).val n := fun i =>
    exists_label L hprime _ (by rw [hprod]; exact Nat.gcd_dvd_right _ _)
  choose xs hxs using hplace
  let C : Cfg (Vertex L) (Fin n) := fun x =>
    ((Finset.univ.filter fun i => xs i = x).val.map fun i => {i})
  have hgoodC : AllGood (good g 1 L) C := by
    intro x b hb
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hb
    have hix : xs i = x := by simpa using hi
    subst hix
    refine ⟨Multiset.singleton_ne_zero i, ?_, ?_⟩
    · rw [one_mul, hxs, wt_singleton]
      exact Nat.gcd_dvd_left _ _
    · rw [one_mul, hxs, wt_singleton]
  have hsize : size C = n := by
    simp only [size, C, Multiset.card_map, Finset.card_val]
    rw [← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (xs i)),
      Finset.card_univ, Fintype.card_fin]
  have hpay : pay C = (Finset.univ : Finset (Fin n)).val := by
    simp only [pay, C]
    rw [← Multiset.sum_map_singleton (Finset.univ : Finset (Fin n)).val]
    rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_fiberwise Finset.univ xs]
    exact Finset.sum_congr rfl fun x _ => rfl
  obtain ⟨R, hRc, hRg, hRs⟩ := hasGoodPayloads_top_of_prod_le_size
    (Nat.primeFactorsList_sorted n).pairwise
    (fun p hp => (hprime p hp).two_le) (adm_good g L (fun p hp => (hprime p hp).pos) 1) hgoodC
    (by rw [hprod, hsize])
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hRc
  obtain ⟨hb0, hbdvd, hbcost⟩ := hRg b (Multiset.mem_singleton_self b)
  rw [label_top, hprod, one_mul] at hbdvd hbcost
  rw [Multiset.sum_singleton, hpay] at hRs
  have hnodup : b.Nodup := Multiset.nodup_of_le hRs (Finset.univ).nodup
  have hsum_eq : ∀ {M : Type} [AddCommMonoid M] (f : Fin n → M),
      ∑ i ∈ b.toFinset, f i = (b.map f).sum := by
    intro M _ f
    rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  refine ⟨b.toFinset, Multiset.toFinset_nonempty.mpr hb0, ?_, ?_⟩
  · rw [hsum_eq]
    have hval : ((wt (fun i => (g i).val) b : ℕ) : ZMod n) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hbdvd
    rw [wt, AddMonoidHom.comp_apply, Multiset.coe_mapAddMonoidHom,
      Multiset.coe_sumAddMonoidHom, Nat.cast_multiset_sum, Multiset.map_map] at hval
    simpa [Function.comp_def, ZMod.natCast_zmod_val] using hval
  · have hord : ∀ i, (1 : ℚ) / addOrderOf (g i) = (Nat.gcd (g i).val n : ℚ) / n := by
      intro i
      have h1 : addOrderOf (g i) = n / Nat.gcd n (g i).val := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (g i)]
        exact ZMod.addOrderOf_coe _ hn.ne'
      have hg0 : (Nat.gcd n (g i).val : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.gcd_pos_of_pos_left _ hn).ne'
      rw [h1, Nat.cast_div (Nat.gcd_dvd_left _ _) hg0, Nat.gcd_comm]
      field_simp
    rw [Finset.sum_congr rfl fun i _ => hord i, ← Finset.sum_div,
      div_le_one (by exact_mod_cast hn), hsum_eq]
    have : ((b.map fun i => (Nat.gcd (g i).val n : ℚ)).sum) =
        ((wt (fun i => Nat.gcd (g i).val n) b : ℕ) : ℚ) := by
      simp [wt, Nat.cast_multiset_sum]
    rw [this]
    exact_mod_cast hbcost

end MetaMathlibExt

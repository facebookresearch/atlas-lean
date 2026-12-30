/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GobelHalfPrimeResidueWalk
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GobelNonIntegralityDiagonalIsZigzagBelowGobelResidueWalkOfOdd
import MathlibExt.NumberTheory.GobelNonIntegralityGobelResidueWalkEvenChainOfOneModFour
import MathlibExt.NumberTheory.LegendreSymbol.QuadraticPolynomialSum

/-!
# Even seeds giving a non-$p$-integral Göbel term

For a prime $p \equiv 1 \pmod 4$ with $p \ge 13$, the terminal values of the even walks
are ordered. To rule out a jump from zero to $p$ between adjacent even seeds, we compare
one walk with the other read backwards, as in the barrier argument of Kobayashi and Seki.
A crossing forces both walks to travel straight until absorption. We rule this out here
by summing the quadratic character of $x(x-d)$, where $d$ is halfway between the seeds:
the sum forces $2d=p+1$, and then the signs would alternate from $1$ to $4$, both squares.

## References

* [Y. Kobayashi and S. Seki, *A Note on Non-Integrality of the (k, l)-Göbel Sequences*
  (Theorem 1(b), pp. 4, 8, and proof of Theorem 15, p. 10)][kobayashi2026nonintegrality]
-/

namespace MetaMathlibExt

open Finset
open scoped Fin.CommRing

section

variable {p : ℕ} [Fact p.Prime]

local notation "χ" => quadraticChar (ZMod p)

private theorem character_neg_of_one_mod_four (hmod : p % 4 = 1) (x : ZMod p) :
    χ (-x) = χ x := by
  have h : χ (-1) = 1 := (quadraticChar_one_iff_isSquare (by simp)).mpr
    (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
  rw [← neg_one_mul x, map_mul, h, one_mul]

-- The field character also gives the correct increment at both absorbing endpoints.
private theorem walk_increment {l n : ℕ} (hl : l < p) (hn : 1 ≤ n) (hnp : n < p) :
    (gobelResidueWalk p l (n + 1) : ℤ) = gobelResidueWalk p l n +
      χ n * χ (gobelResidueWalk p l n) ∧
    (((gobelResidueWalk p l n = 0 ∨ gobelResidueWalk p l n = p) ∧
      gobelResidueWalk p l (n + 1) = gobelResidueWalk p l n) ∨
      (0 < gobelResidueWalk p l n ∧ gobelResidueWalk p l n < p ∧
        (gobelResidueWalk p l (n + 1) = gobelResidueWalk p l n + 1 ∨
          gobelResidueWalk p l n = gobelResidueWalk p l (n + 1) + 1))) := by
  by_cases hz : gobelResidueWalk p l n = 0
  · simp [gobelResidueWalk_succ_of_eq_zero p l n hn hz, hz]
  by_cases ht : gobelResidueWalk p l n = p
  · simp [gobelResidueWalk_succ_of_eq_prime p l n hn ht, ht]
  have hw := lt_of_le_of_ne (gobelResidueWalk_le p l hl n) ht
  have hw0 := Nat.pos_of_ne_zero hz
  have hsign := quadraticChar_dichotomy (mul_ne_zero
    ((ZMod.natCast_eq_zero_iff n p).not.mpr (Nat.not_dvd_of_pos_of_lt hn hnp))
    ((ZMod.natCast_eq_zero_iff _ p).not.mpr (Nat.not_dvd_of_pos_of_lt hw0 hw)))
  rw [gobelResidueWalk_succ_of_between p l n hn ⟨hw0, hw⟩]
  simp only [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast, ← map_mul]
  rcases hsign with h | h <;> rw [h] <;> omega

-- A walk can reach either edge of its speed cone only if all preceding steps had
-- the extremal sign. The parity assertion applies only before absorption.
private theorem walk_cone {l n : ℕ} (hl : l < p) (he : Even l) (hn : 1 ≤ n) (hnp : n ≤ p) :
    l + 1 ≤ gobelResidueWalk p l n + n ∧ gobelResidueWalk p l n + 1 ≤ l + n ∧
    (gobelResidueWalk p l n = 0 ∨ gobelResidueWalk p l n = p ∨
      (gobelResidueWalk p l n + n) % 2 = 1) ∧
    (gobelResidueWalk p l n + n = l + 1 →
      ∀ i : ℕ, 1 ≤ i → i < n → χ i * χ ((l + 1 - i : ℕ) : ZMod p) = -1) ∧
    (gobelResidueWalk p l n + 1 = l + n →
      ∀ i : ℕ, 1 ≤ i → i < n → χ i * χ ((l + i - 1 : ℕ) : ZMod p) = 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [gobelResidueWalk_one]
    have := Nat.even_iff.mp he
    exact ⟨le_rfl, le_rfl, by omega, fun _ i hi hi' => by omega, fun _ i hi hi' => by omega⟩
  | succ n hn ih =>
    obtain ⟨hlo, hhi, hpar, hdown, hup⟩ := ih (by omega)
    obtain ⟨heq, hmove⟩ := walk_increment hl hn hnp
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · intro h i hi hin
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hin) with hit | rfl
      · exact hdown (by omega) i hi hit
      rw [show l + 1 - i = gobelResidueWalk p l i by omega]
      omega
    · intro h i hi hin
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hin) with hit | rfl
      · exact hup (by omega) i hi hit
      rw [show l + i - 1 = gobelResidueWalk p l i by omega]
      omega

-- The descending and ascending runs of lengths d - 1 and t - 1 account for
-- every nonzero summand of the quadratic character sum with roots 0 and d.
private theorem midpoint_of_straight_runs {d t : ℕ} (hmod : p % 4 = 1)
    (hd : 0 < d) (ht : 0 < t) (hdt : d + t = p)
    (hdown : ∀ i : ℕ, 1 ≤ i → i < d → χ i * χ ((d - i : ℕ) : ZMod p) = -1)
    (hup : ∀ i : ℕ, 1 ≤ i → i < t → χ i * χ ((d + i : ℕ) : ZMod p) = 1) :
    d = t + 1 := by
  let f (x : ZMod p) := χ x * χ (x - d)
  have hd0 : (d : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff d p).not.mpr (Nat.not_dvd_of_pos_of_lt hd (by omega))
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hsum : ∑ x : ZMod p, f x = -1 := by
    have h := FiniteField.sum_quadraticChar_quadratic hchar (a := 1) one_ne_zero (-d) 0
    rw [mul_zero, sub_zero, ite_eq_right (pow_ne_zero _ (neg_ne_zero.mpr hd0)), map_one,
      mul_one] at h
    refine Eq.trans (sum_congr rfl fun x _ => ?_) h
    dsimp [f]
    rw [← map_mul]
    congr 1
    ring
  have hsplit : (∑ i ∈ range (d + t), f i) = -1 := by
    rw [hdt, ← Fin.sum_univ_eq_sum_range (fun i : ℕ => f i), ← hsum,
      ← (ZMod.finEquiv p).toEquiv.sum_comp f]
    refine sum_congr rfl fun i _ => ?_
    change f (i.val : ZMod p) = f (ZMod.finEquiv p i)
    rw [← map_natCast (ZMod.finEquiv p), Fin.cast_val_eq_self]
  have hleft : (∑ i ∈ Ico 1 d, f i) = ∑ _i ∈ Ico 1 d, (-1 : ℤ) := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi, hid⟩ := mem_Ico.mp hi
    dsimp [f]
    rw [← neg_sub (d : ZMod p) i, character_neg_of_one_mod_four hmod,
      ← Nat.cast_sub hid.le, hdown i hi hid]
  have hright : (∑ i ∈ Ico 1 t, f ↑(d + i)) = ∑ _i ∈ Ico 1 t, (1 : ℤ) := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi, hit⟩ := mem_Ico.mp hi
    dsimp [f]
    rw [show ((d + i : ℕ) : ZMod p) - d = i by simp, mul_comm, hup i hi hit]
  rw [sum_range_add, sum_range_eq_add_Ico _ hd, sum_range_eq_add_Ico _ ht, hleft, hright] at hsplit
  simp [f] at hsplit
  omega

-- At the forced midpoint, the two sign rules overlap and make the signs alternate
-- from 1 to 4, although both endpoints are squares.
private theorem no_straight_runs {d t : ℕ} (hmod : p % 4 = 1) (hp13 : 13 ≤ p)
    (hd : 0 < d) (ht : 0 < t) (hdt : d + t = p)
    (hdown : ∀ i : ℕ, 1 ≤ i → i < d → χ i * χ ((d - i : ℕ) : ZMod p) = -1)
    (hup : ∀ i : ℕ, 1 ≤ i → i < t → χ i * χ ((d + i : ℕ) : ZMod p) = 1) : False := by
  have hmid := midpoint_of_straight_runs hmod hd ht hdt hdown hup
  have halt (i : ℕ) (hi : 1 ≤ i) (hi3 : i ≤ 3) : χ ↑(i + 1) = -χ i := by
    have h₁ := hdown (i + 1) (by omega) (by omega)
    have h₂ := hup i hi (by omega)
    have he : ((d - (i + 1) : ℕ) : ZMod p) = -↑(d + i : ℕ) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show d - (i + 1) + (d + i) = p by omega, ZMod.natCast_self]
    rw [he, character_neg_of_one_mod_four hmod] at h₁
    apply mul_right_cancel₀ (right_ne_zero_of_mul (h₂ ▸ one_ne_zero : χ i * χ ↑(d + i) ≠ 0))
    rw [neg_mul, h₁, h₂]
  have hfour : χ ((4 : ℕ) : ZMod p) = 1 := by
    have htwo : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
    simpa [show (2 : ZMod p) ^ 2 = 4 by norm_num] using quadraticChar_sq_one' htwo
  rw [halt 3 (by decide) (by decide), halt 2 (by decide) (by decide),
    halt 1 (by decide) (by decide)] at hfour
  norm_num at hfour

-- With k + n = p, a crossing from A(k+1) + B(n) < p to A(k) + B(n+1) ≥ p
-- can occur only at the absorbing endpoints. At A(k) + B(n) = p, the two
-- increments agree; at p - 1, parity rules out two interior values.
private theorem crossing_forces_endpoints {l k n : ℕ} (hmod : p % 4 = 1)
    (hl : l + 2 < p) (he : Even l) (hk : 1 ≤ k) (hn : 1 ≤ n) (hkn : k + n = p)
    (hbefore : gobelResidueWalk p l (k + 1) + gobelResidueWalk p (l + 2) n < p)
    (hafter : p ≤ gobelResidueWalk p l k + gobelResidueWalk p (l + 2) (n + 1)) :
    gobelResidueWalk p l k = 0 ∧ gobelResidueWalk p (l + 2) (n + 1) = p ∧ k % 2 = 0 := by
  have hl' : l < p := by omega
  obtain ⟨hA, hmA⟩ := walk_increment hl' hk (by omega)
  obtain ⟨hB, hmB⟩ := walk_increment hl hn (by omega)
  have hsum : gobelResidueWalk p l k + gobelResidueWalk p (l + 2) n = p - 1 := by
    by_contra h
    have hxy : gobelResidueWalk p l k + gobelResidueWalk p (l + 2) n = p := by omega
    have hmirror (a b : ℕ) (hab : a + b = p) : χ a = χ b := by
      have heq : (a : ZMod p) = -b := eq_neg_of_add_eq_zero_left (by
        rw [← Nat.cast_add, hab, ZMod.natCast_self])
      rw [heq, character_neg_of_one_mod_four hmod]
    rw [hmirror _ _ hkn, hmirror _ _ hxy] at hA
    omega
  have hparA := (walk_cone hl' he hk (by omega)).2.2.1
  have hparB := (walk_cone hl (he.add even_two) hn (by omega)).2.2.1
  omega

private theorem no_adjacent_endpoint_jump {l : ℕ} (hmod : p % 4 = 1) (hp13 : 13 ≤ p)
    (hl : l + 2 < p) (he : Even l) (hz : gobelResidueWalk p l p = 0)
    (hp : gobelResidueWalk p (l + 2) p = p) : False := by
  let P (j : ℕ) := j < p ∧ p ≤ gobelResidueWalk p l (p - j) + gobelResidueWalk p (l + 2) (j + 1)
  have hstart : ¬ P 0 := by simp [P, hz, gobelResidueWalk_one, hl.not_ge]
  have hfinish : P (p - 1) := by
    dsimp [P]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p), hp]
    omega
  obtain ⟨j, hbefore, hj, hafter⟩ :=
    Nat.exists_not_and_succ_of_not_zero_of_exists hstart ⟨_, hfinish⟩
  let k := p - (j + 1)
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkn : k + (j + 1) = p := by dsimp [k]; omega
  have hlt := lt_of_not_ge (fun h => hbefore ⟨by omega, h⟩)
  rw [show p - j = k + 1 by omega] at hlt
  obtain ⟨hzero, htop, hke⟩ := crossing_forces_endpoints hmod hl he hk (by omega) hkn hlt hafter
  -- The two cones allow just one step of slack. Parity puts it on the zero side,
  -- where the walk must already have reached zero at the preceding (odd) time.
  have hl' : l < p := by omega
  have hlo := (walk_cone hl' he hk (by omega)).1
  obtain ⟨_, hhi, _, _, hup⟩ := walk_cone hl (he.add even_two) (n := j + 1 + 1)
    (by omega) (by omega)
  have hle := Nat.even_iff.mp he
  have hkeq : k = l + 2 := by omega
  rw [hkeq] at hzero
  obtain ⟨_, _, hpar, hdown, _⟩ := walk_cone hl' he (n := l + 1) (by omega) (by omega)
  have hm := (walk_increment hl' (n := l + 1) (by omega) (by omega)).2
  change gobelResidueWalk p l (l + 1 + 1) = 0 at hzero
  rw [hzero] at hm
  have hprev : gobelResidueWalk p l (l + 1) = 0 := by omega
  refine no_straight_runs hmod hp13 (d := l + 1) (t := j + 1 + 1) (by omega) (by omega)
    (by omega) (hdown (by omega)) ?_
  · intro i hi hit
    rw [show l + 1 + i = l + 2 + i - 1 by omega]
    exact hup (by omega) i hi hit

-- The last seed reaches p in one step and stays there.
private theorem final_seed_hits_prime (hmod : p % 4 = 1) : gobelResidueWalk p (p - 1) p = p := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have h := (walk_increment (by omega : p - 1 < p) (n := 1) le_rfl hp.one_lt).1
  have he : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [gobelResidueWalk_one, he, Nat.cast_one, character_neg_of_one_mod_four hmod, map_one,
    mul_one] at h
  change (gobelResidueWalk p (p - 1) 2 : ℤ) = ((p - 1 : ℕ) : ℤ) + 1 at h
  suffices ∀ n : ℕ, 2 ≤ n → gobelResidueWalk p (p - 1) n = p from this p hp2
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ n hn ih => exact gobelResidueWalk_succ_of_eq_prime _ _ _ (by omega) ih

private theorem terminal_mono (hmod : p % 4 = 1) {a b : ℕ} (ha : Even a) (hb : Even b)
    (hab : a ≤ b) (hbp : b < p) : gobelResidueWalk p a p ≤ gobelResidueWalk p b p := by
  have hp : p.Prime := Fact.out
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  have hij : i ≤ j := by omega
  clear hab
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h := (gobelResidueWalk_even_chain_of_one_mod_four p hp hmod (j + j) ⟨j, rfl⟩
      (by omega)).le (n := p) hp.pos le_rfl
    rw [show j + 1 + (j + 1) = j + j + 2 by omega]
    exact (ih (by omega)).trans (by exact_mod_cast h)

end

/-- **Unique boundary pair for Göbel sequences when $p \equiv 1 \pmod 4$.** Let $g_{k,l}$ denote
the $(k, l)$-Göbel sequence and let $p \ge 13$ be a prime with $p \equiv 1 \pmod 4$. Then there
is exactly one pair $(l_L, l_R)$ of even natural numbers with $2 \le l_L < l_R \le p-1$ such
that, for every even natural number $l < p$, the $p$-adic valuation of $g_{(p-1)/2,\,l}(p)$ is
nonnegative (the valuation of $0$ is taken to be $0$) if and only if $l < l_L$ or $l_R \le l$.

Thus the even $l < p$ split into the three intervals $l < l_L$, $l_L \le l < l_R$ and
$l_R \le l$, and $g_{(p-1)/2,\,l}(p)$ lies in $\mathbb{Z}_{(p)}$ exactly on the outer two.

Source: Yuh
Kobayashi and Shin-ichiro Seki, *A Note on Non-Integrality of the (k, l)-Göbel Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.3.8, Theorem 1(b), unique decomposition. -/
public theorem gobelSequence_half_pred_unique_even_localization_decomposition
    (p : ℕ) (hp : p.Prime) (hmod : p % 4 = 1) (hp13 : 13 ≤ p) :
    ∃! bounds : ℕ × ℕ,
      Even bounds.1 ∧ Even bounds.2 ∧ 2 ≤ bounds.1 ∧ bounds.1 < bounds.2 ∧
      bounds.2 ≤ p - 1 ∧
      ∀ l, Even l → l < p →
        (0 ≤ padicValRat p (gobelSequence ((p - 1) / 2) l p) ↔
          l < bounds.1 ∨ bounds.2 ≤ l) := by
  have : Fact p.Prime := ⟨hp⟩
  let w (l : ℕ) := gobelResidueWalk p l p
  have hz : w 0 = 0 := by
    suffices ∀ n : ℕ, 1 ≤ n → gobelResidueWalk p 0 n = 0 from this p hp.pos
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact gobelResidueWalk_succ_of_eq_zero _ _ _ hn ih
  -- Take the first even seed not ending at zero, and the first ending at p.
  have htop : ∃ l, Even l ∧ l < p ∧ w l = p :=
    ⟨p - 1, Nat.even_iff.mpr (by omega), by omega, final_seed_hits_prime hmod⟩
  have hpos : ∃ l, Even l ∧ l < p ∧ w l ≠ 0 := by
    obtain ⟨l, he, hl, ht⟩ := htop
    exact ⟨l, he, hl, by omega⟩
  let L := Nat.find hpos
  let R := Nat.find htop
  obtain ⟨hLe, hLp, hL⟩ : Even L ∧ L < p ∧ w L ≠ 0 := Nat.find_spec hpos
  obtain ⟨hRe, hRp, hR⟩ : Even R ∧ R < p ∧ w R = p := Nat.find_spec htop
  have hL2 : 2 ≤ L := by
    have hne : L ≠ 0 := fun e => hL (e ▸ hz)
    have := Nat.even_iff.mp hLe
    omega
  have left (l : ℕ) (he : Even l) (hl : l < p) : w l = 0 ↔ l < L := by
    constructor
    · intro heq
      by_contra! h
      have hle : w L ≤ w l := terminal_mono hmod hLe he h hl
      omega
    · intro h
      by_contra hne
      exact Nat.find_min hpos h ⟨he, hl, hne⟩
  have right (l : ℕ) (he : Even l) (hl : l < p) : w l = p ↔ R ≤ l := by
    refine ⟨fun e => Nat.find_min' htop ⟨he, hl, e⟩, fun h => ?_⟩
    exact le_antisymm (gobelResidueWalk_le p l hl p)
      (hR ▸ terminal_mono hmod hRe he h hl)
  have hLR : L < R := by
    have hle : L ≤ R := Nat.find_min' hpos ⟨hRe, hRp, by omega⟩
    refine hle.lt_of_ne fun heq => ?_
    have he : Even (L - 2) := Nat.even_iff.mpr (by have := Nat.even_iff.mp hLe; omega)
    apply no_adjacent_endpoint_jump hmod hp13 (by omega : L - 2 + 2 < p) he
      ((left _ he (by omega)).mpr (by omega))
    rwa [Nat.sub_add_cancel hL2, heq]
  have hiff (l : ℕ) (he : Even l) (hl : l < p) :
      0 ≤ padicValRat p (gobelSequence ((p - 1) / 2) l p) ↔ l < L ∨ R ≤ l :=
    (gobelSequence_half_pred_congruent_residue_walk p l hp (hp.odd_of_ne_two (by omega))
      (by omega)).2.trans (or_congr (left l he hl) (right l he hl))
  refine ⟨(L, R), ⟨hLe, hRe, hL2, hLR, Nat.le_sub_one_of_lt hRp, hiff⟩, ?_⟩
  -- Two candidate pairs must give the same answers at all four endpoints.
  rintro ⟨a, b⟩ ⟨ha, hb, ha2, hab, hbp, h⟩
  dsimp only at ha hb ha2 hab hbp h ⊢
  have agree (l : ℕ) (he : Even l) (hl : l < p) : l < a ∨ b ≤ l ↔ l < L ∨ R ≤ l :=
    (h l he hl).symm.trans (hiff l he hl)
  have := agree L hLe hLp
  have := agree a ha (by omega)
  have := agree R hRe hRp
  have := agree b hb (by omega)
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

end MetaMathlibExt

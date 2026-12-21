/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Stream.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import MathlibExt.Combinatorics.Words.EquilibriousWord
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.EReal.Lemmas
import MathlibExt.Combinatorics.Words.BalancedPrefixPositions
import MathlibExt.Combinatorics.Words.PisaRelativePosition


/-!
# Eventually linear relative position functions with positive slope

For a fixed point starting with `a` of `a ↦ a^(k-r) b a^r`, `b ↦ a`, with
`1 ≤ k` and `r < k`, the relative position is `kn - r` at positive ranks.
Counting letters in substitution images establishes infinite occurrence of both letters.
Iterated deletion and equilibrious prefixes then give the eventual intercept `qk - r`.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Proposition 65
  (`jis-2025-25.1.5-prop-65`).
-/

namespace MetaMathlibExt

open scoped Count in
/-- **Fixed points with positive relative positions contain both letters infinitely often.**
Let $\varrho$ be a substitution on $\{a, b\}$ whose images of both letters contain $a$, and let
$w$ be an infinite word that is a fixed point of $\varrho$ (`IsSubstitutionImage ϱ w w`). If the
relative position $r_w(n)$ is positive for every $n \ge 1$, then both $a$ and $b$ occur
infinitely often in $w$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Definition 2
(relative position). This lemma is proved here. -/
public theorem bothLettersInfinite_of_positive_positions (ϱ : Bool → List Bool)
    (w : ℕ → Bool) (hw : IsSubstitutionImage ϱ w w) (hϱ : ∀ x, true ∈ ϱ x)
    (hpos : ∀ n, 1 ≤ n → 0 < relativePosition w n) : BothLettersInfinite w := by
  classical
  have ha : {i | w i = true}.Infinite := by
    intro hf
    let m := hf.toFinset.card + 1
    let l := (List.ofFn fun i : Fin m => w i).flatMap ϱ
    have lower : m ≤ l.count true := by
      rw [List.count_flatMap]
      have h := List.length_le_sum_of_one_le
        ((List.ofFn fun i : Fin m => w i).map (List.count true ∘ ϱ)) (by
          intro c hc
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
          exact List.count_pos_iff.mpr (hϱ x))
      simpa only [List.length_map, List.length_ofFn] using h
    have agree (i : Fin l.length) : w i = l[i.val] := by
      have h := hw.2 m i i.isLt
      change w i = l.getD i false at h
      simpa only [List.getD_eq_getElem _ _ i.isLt] using h
    let e : {i : Fin l.length // l[i.val] = true} ≃ {i : ℕ // i < l.length ∧ w i = true} :=
      { toFun := fun i => ⟨i.1, i.1.isLt, (agree i.1).trans i.2⟩
        invFun := fun i => ⟨⟨i.1, i.2.1⟩, (agree ⟨i.1, i.2.1⟩).symm.trans i.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have count : l.count true = Nat.count (fun i => w i = true) l.length := by
      calc
        l.count true = ({i : Fin l.length | l[i.val] = true} : Finset _).card := by
          conv_lhs => rw [List.count_eq_countP, ← List.ofFn_getElem (xs := l)]
          simp only [List.countP_ofFn, beq_iff_eq]
        _ = Fintype.card {i : Fin l.length // l[i.val] = true} :=
          (Fintype.card_subtype _).symm
        _ = Fintype.card {i : ℕ // i < l.length ∧ w i = true} := Fintype.card_congr e
        _ = Nat.count (fun i => w i = true) l.length :=
          (Nat.count_eq_card_fintype _ _).symm
    have upper := Nat.count_le_card hf l.length
    rw [count] at lower
    dsimp [m] at lower
    omega
  refine ⟨ha, ?_⟩
  intro hf
  let n := hf.toFinset.card + 1
  have zero : letterPosition w false n = 0 := by
    exact Nat.nth_of_card_le hf (by dsimp [n]; omega)
  have h := hpos n (by dsimp [n]; omega)
  rw [relativePosition, zero] at h
  omega

private theorem deletion_iterate_positions (w : ℕ → Bool) (hw : BothLettersInfinite w)
    (t : ℕ) : ∃ N, ∀ n, N < n →
      relativePosition (deletion^[t] w) n = relativePosition w (n + t) := by
  have hinf (s : ℕ) : BothLettersInfinite (deletion^[s] w) := by
    induction s with
    | zero => exact hw
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact bothLettersInfinite_deletion ih
  induction t with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := relativePosition_deletion_eventually_eq (hinf t)
    refine ⟨max N M, fun n hn => ?_⟩
    rw [Function.iterate_succ_apply', hM n (by omega), hN (n + 1) (by omega)]
    congr 1
    omega

/-- **Eventually linear relative position functions with positive slope.** Let $k \ge 1$, $q$
and $c$ be integers with $0 \le c \le k - 1$, and put $j = qk - c$. Let $w$ be an infinite word
over $\{a, b\}$ that starts with $a$ and is a fixed point of the Pisa substitution
$\sigma_{k-c,c,1}$, given by $a \mapsto a^{k-c} b a^c$ and $b \mapsto a$. For an infinite word $v$
write $r_v$ for its relative position function, and let $D$ be the deletion operator, which
deletes the first $b$ and then the first $a$ of a word. (a) If $q \ge 0$, then
$r_{D^q(w)}(n) = kn + j$ for all sufficiently large $n$. (b) If $q < 0$, then for every finite
word $u$ over $\{a, b\}$ of length $-2q$ in which $a$ and $b$ occur equally often (an
equilibrious word), $r_{uw}(n) = kn + j$ for all sufficiently large $n$.

The paper takes $w$ to be the fixed point of $\sigma_{1,k-1,1}$ for every $c$, which is false
unless $c = k - 1$: for $k = 2$ and $j = 2$ ($q = 1$, $c = 0$) that fixed point has
$r_{D(w)}(n) = 2n + 1$ (Theorem 64(c)), not $2n + 2$. The substitution $\sigma_{k-c,c,1}$ is the
one Theorem 64(b) provides ($r_w(n) = kn - c$), from which $D$ (with $r_{D(w)}(n) = r_w(n+1)$
for words that start with $ab$ or $ba$ and contain both letters infinitely often) and
equilibrious prefixes (Lemma 22) shift the index by $q$, giving every progression $kn + j$ with
$k \ge 1$; for $c = k - 1$ it is the paper's $\sigma_{1,k-1,1}$. The paper writes $k \ge 0$, but
the range $0 \le c \le k - 1$ is then empty.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Proposition 65
(`jis-2025-25.1.5-prop-65`). -/
public theorem relativePosition_eventually_eq_linear (k r : ℕ) (hk : 1 ≤ k) (hr : r < k)
    (q j : ℤ) (hj : j = q * k - r) (w : ℕ → Bool)
    (hw : IsSubstitutionImage (fun x : Bool => if x then List.replicate (k - r) true ++ [false] ++
        List.replicate r true else List.replicate 1 true) w w)
    (hw0 : w 0 = true) :
    (0 ≤ q → ∀ᶠ n in Filter.atTop, relativePosition (deletion^[q.toNat] w) n = k * n + j) ∧
      (q < 0 → ∀ u : List Bool, u.length = 2 * (-q).toNat →
        IsEquilibriousWord (u.map fun x => if x then 0 else 1) →
          ∀ᶠ n in Filter.atTop, relativePosition (u ++ₛ w) n = k * n + j)
    := by
  have base (n : ℕ) (hn : 1 ≤ n) : relativePosition w n = (k : ℤ) * n - r := by
    have h := pisa_relativePosition_of_letterPosition_b (k - r) r 1 (by omega)
      le_rfl hw hw0 n hn
    have hkr : ((k - r : ℕ) : ℚ) = (k : ℚ) - r := Nat.cast_sub (by omega)
    norm_num [hkr] at h
    apply Int.cast_injective (α := ℚ)
    push_cast
    simpa only [sub_eq_add_neg] using h
  have hinf : BothLettersInfinite w := by
    apply bothLettersInfinite_of_positive_positions _ w hw
    · intro x
      cases x <;> simp [List.mem_replicate, Nat.ne_of_gt (Nat.sub_pos_of_lt hr)]
    · intro n hn
      rw [base n hn]
      have hmul : (k : ℤ) ≤ (k : ℤ) * n := by
        exact le_mul_of_one_le_right (by omega) (by exact_mod_cast hn)
      have hlt : (r : ℤ) < k := by exact_mod_cast hr
      omega
  constructor
  · intro hq
    obtain ⟨N, hN⟩ := deletion_iterate_positions w hinf q.toNat
    refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn => ?_⟩
    rw [hN n (by omega), base (n + q.toNat) (by omega), hj, Int.natCast_add,
      Int.toNat_of_nonneg hq]
    ring
  · intro hq u hu hequi
    let t := (-q).toNat
    have ht : (t : ℤ) = -q := Int.toNat_of_nonneg (by omega)
    refine Filter.eventually_atTop.mpr ⟨t + 1, fun n hn => ?_⟩
    have hnt : 1 ≤ n - t := by omega
    have shift := (letterPosition_prepend_equilibrious u hu hequi hinf (n - t) hnt).2.2
    rw [Nat.sub_add_cancel (by omega)] at shift
    rw [shift, base (n - t) hnt, hj, Nat.cast_sub (by omega), ht]
    ring

end MetaMathlibExt

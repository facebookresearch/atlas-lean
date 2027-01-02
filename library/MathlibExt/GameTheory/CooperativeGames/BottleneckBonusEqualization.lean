/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Financing a stable bottleneck standard

Every member of a team chooses an effort, and the team's common reliability is the
smallest individual effort. At a common effort $0 \le z \le 1$ the team succeeds with
probability $z(2-z)$. A unilateral reduction from a common standard sets the bottleneck.
With at least two members and positive unit costs as in `budget`, raising one effort from
a common standard leaves the minimum unchanged and costs more.
For a singleton it is a common reset, already tested below. Stability of a common standard
is tested against individual reductions and against joint resets of the common effort. -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BottleneckBonusEqualization
open Finset

/-- **Net payoff at a common effort.** For all real $v, c, z$,
$\mathrm{net}(v,c,z) = v\,z(2-z) - c\,z$. For $0 \le z \le 1$, $z(2-z) = 1-(1-z)^2$
is the probability that at least one of two independent trials of reliability $z$
succeeds, so this is the expected payoff, at common effort $z$, of a member with stake
$v$ in success who pays $c$ per unit of effort.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 12.2, p. 205, compares allocations
with group alternatives. The effort technology and financial stakes are defined here. -/
def net (v c z : ℝ) := v * z * (2 - z) - c * z

private theorem peak (v c : ℝ) (vc : c < v) (cp : 0 < c) :
    let z := 1 - c / (2 * v)
    z ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 * (1 - z) * v=c ∧ ∀ x, net v c z - net v c x=v * (x - z) ^ 2 := by
  intro z; have vp : 0<v := cp.trans vc; have tw : 0<2 * v := by linarith
  have a : c / (2 * v)<1 := (div_lt_one tw).2 (by linarith)
  have b := div_pos cp tw; have eq : 2 * (1 - z) * v=c := by dsimp [z]; field_simp; ring
  refine ⟨⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩, eq, ?_⟩
  intro x; dsimp [net]; rw [← eq]; ring

/-- **The largest existing stake per cost fixes the cheapest stable bonus pool.**
Let $I$ be a finite set of members, with real stakes $v_i$ and unit costs $c_i$
satisfying $0 < c_i < v_i$ for every $i$. Let $k$ be a member with the largest ratio
$R = v_k/c_k$, so $v_i/c_i \le R$ for every $i$; put $C = \sum_i c_i$ and
$V = \sum_i v_i$. Call bonuses $b_i$ and a common effort $s$ *stable* if every
$b_i \ge 0$, $0 \le s \le 1$, for every member $i$ and every $0 \le x \le s$,
$\mathrm{net}(v_i+b_i, c_i, x) \le \mathrm{net}(v_i+b_i, c_i, s)$, and no common
effort $0 \le x \le 1$ gives a larger total $\sum_i \mathrm{net}(v_i+b_i, c_i, x)$
than $s$ does. Then:
* $(b, s)$ is stable if and only if there is $g \ge R$ with $b_i = g\,c_i - v_i$ for
  every $i$ and $s = 1 - 1/(2g)$;
* the bonuses $b_i = R\,c_i - v_i$ with effort $1 - 1/(2R)$ are stable;
* every stable $(b, s)$ has $\sum_i b_i \ge R\,C - V$, with equality if and only if
  $b_i = R\,c_i - v_i$ for every $i$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 12.2, p. 205, supplies the group
comparison. The bonus budget and unique financing schedule are derived here. -/
theorem budget {I : Type*} [Fintype I] (v c : I → ℝ) (cp : ∀ i, 0 < c i) (vc : ∀ i, c i < v i)
    (k : I) (rich : ∀ i, v i / c i ≤ v k / c k) :
    let R := v k / c k; let C := ∑ i, c i; let V := ∑ i, v i; let plan := fun i => R * c i - v i
    let stable := fun (b : I → ℝ) s => (∀ i, 0≤b i) ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ i,∀ x ∈ Set.Icc 0 s, net (v i + b i) (c i) x≤net (v i + b i) (c i) s) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, (∑ i, net (v i + b i) (c i) x)≤∑ i, net (v i + b i) (c i) s
    (∀ b s, stable b s ↔ ∃ g, R≤g ∧ (∀ i, b i=g * c i - v i) ∧ s=1 - 1 / (2 * g)) ∧
      stable plan (1 - 1 / (2 * R)) ∧ ∀ b s, stable b s → R * C - V≤∑ i, b i ∧
        ((∑ i, b i)=R * C - V ↔ b=plan) := by
  classical
  intro R C V plan stable
  have vpos i := (cp i).trans (vc i)
  have Cpos : 0<C := lt_of_lt_of_le (cp k) (single_le_sum (fun i _ => (cp i).le) (mem_univ k))
  have Rpos : 1<R := (lt_div_iff₀ (cp k)).2 (by linarith [vc k])
  have iffS b s : stable b s ↔ ∃ g, R≤g ∧ (∀ i, b i=g * c i - v i) ∧ s=1 - 1 / (2 * g) := by
    constructor
    · rintro ⟨nb, hS, solo, group⟩; let w := fun i => v i + b i; let W := ∑ i, w i
      have big i : c i<w i := by dsimp [w]; linarith [vc i, nb i]
      have total : C<W := sum_lt_sum (fun i _ => (big i).le) ⟨k, mem_univ k, big k⟩
      have pay x : (∑ i, net (v i + b i) (c i) x)=net W C x := by
        dsimp [net, W, C, w]; rw [sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul]
      let z := 1 - C / (2 * W); obtain ⟨zi, ze, gap⟩ := peak W C total Cpos
      have test := group z ⟨zi.1.le, zi.2.le⟩; rw [pay, pay] at test
      have sz : s=z := by
        by_contra ne; have v := mul_pos (Cpos.trans total) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
        nlinarith only [v, test, gap s]
      have sumEq : 2 * (1 - s) * W=C := sz ▸ ze
      have low i : c i≤2 * (1 - s) * w i := by
        let y := 1 - c i / (2 * w i); obtain ⟨yi, ye, loc⟩ := peak _ _ (big i) (cp i)
        by_contra! wrong
        have lt : y<s := by
          by_contra! opposite
          nlinarith only [ye, wrong, mul_le_mul_of_nonneg_right opposite ((cp i).trans (big i)).le]
        have bad := solo i y ⟨yi.1.le, lt.le⟩
        change net (w i) (c i) y≤net (w i) (c i) s at bad
        have loss := mul_pos ((cp i).trans (big i)) (sq_pos_of_ne_zero (sub_ne_zero.mpr lt.ne'))
        nlinarith only [bad, loc s, loss]
      have sum : (∑ i, (2 * (1 - s) * w i - c i))=0 := by
        rw [sum_sub_distrib,← mul_sum]; linarith only [sumEq]
      have all i : 2 * (1 - s) * w i=c i := by
        have bound := single_le_sum (fun j (_ : j ∈ (univ : Finset I)) =>
          sub_nonneg.mpr (low j)) (mem_univ i)
        rw [sum] at bound; linarith only [bound, low i]
      have pp : 0<2 * (1 - s) := by rw [sz]; linarith [zi.2]
      let g := 1 / (2 * (1 - s)); have norm : g * (2 * (1 - s))=1 := div_mul_cancel₀ _ pp.ne'
      have bform i : b i=g * c i - v i := by
        have e := congrArg (fun x : ℝ => g * x) (all i); dsimp [w] at e
        nlinarith only [e, congrArg (fun x : ℝ => x * (v i + b i)) norm]
      refine ⟨g, (div_le_iff₀ (cp k)).2 (by linarith [bform k, nb k]), bform, ?_⟩
      have gp : 0<g := div_pos zero_lt_one pp
      have id : 1 - s=1 / (2 * g) :=
        (eq_div_iff (by positivity : 2 * g≠0)).2 (by nlinarith only [norm])
      linarith only [id]
    · rintro ⟨g, rg, hb, rfl⟩; have gp : 0<g := by linarith
      have nn i : 0≤b i := by
        rw [hb]; exact sub_nonneg.mpr ((div_le_iff₀ (cp i)).1 ((rich i).trans rg))
      have h i : v i + b i=g * c i := by rw [hb]; ring
      have val i x : net (v i + b i) (c i) x≤net (v i + b i) (c i) (1 - 1 / (2 * g)) := by
        obtain ⟨_, _, gap⟩ := peak (v i + b i) (c i) (by linarith [vc i, nn i]) (cp i)
        have ratio : c i / (2 * (v i + b i))=1 / (2 * g) := by rw [h]; field_simp [(cp i).ne']
        rw [ratio] at gap
        have nnv := add_nonneg (vpos i).le (nn i)
        nlinarith only [gap x, mul_nonneg nnv (sq_nonneg (x - (1 - 1 / (2 * g))))]
      refine ⟨nn,⟨?_, ?_⟩, fun i x _ => val i x, fun x _ => sum_le_sum fun i _ => val i x⟩
      · have hi := (div_le_one (by positivity : 0<2 * g)).2 (show 1≤2 * g by linarith); linarith
      · have lo : 0≤1 / (2 * g) := by positivity
        linarith
  have att := (iffS plan (1 - 1 / (2 * R))).2 ⟨R, le_rfl, fun _ => rfl, rfl⟩
  refine ⟨iffS, att, ?_⟩; intro b s ok; obtain ⟨g, rg, hb, _⟩ := (iffS _ _).1 ok
  have bill (q : ℝ) : (∑ i, (q * c i - v i))=q * C - V := by rw [sum_sub_distrib,← mul_sum]
  have sum : (∑ i, b i)=g * C - V := by simp_rw [hb]; exact bill g
  rw [sum]; refine ⟨by nlinarith only [mul_le_mul_of_nonneg_right rg Cpos.le], ?_, ?_⟩
  · intro e; have eq : g=R := mul_right_cancel₀ Cpos.ne' (by linarith only [e] : g * C=R * C)
    funext i; rw [hb, eq]
  · intro eq; have v := congrFun eq k; change b k=R * c k - _ at v
    have e : g=R := mul_right_cancel₀ (cp k).ne' (by linarith only [v, hb k] : g * c k=R * c k)
    rw [e]

end MathlibExt.GameTheory.BottleneckBonusEqualization

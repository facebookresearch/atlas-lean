/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Conservation and equilibrium extraction from a common stock -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CommonStockHarvest
open Finset Real

/-- **Log utility of a harvest and a remaining stock.** For real numbers $d$, $y$ and $R$,
`utility d y R` is $\log y + d\log R$: an agent who harvests $y$ from a common stock and leaves
the stock $R$, with continuation weight $d$, values its own use at $\log y$ and the remaining
stock at $d\log R$. No condition is placed on $d$, $y$ or $R$; at $y\le 0$ or $R\le 0$ the value
follows Mathlib's convention for `Real.log` ($\log 0=0$ and $\log x=\log|x|$).

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.3.2, p. 82, models a common
environmental effect. The log-stock extraction payoff is defined here. -/
def utility (d y R : ℝ) := log y + d * log R

private theorem tangent {y x : ℝ} (py : 0 < y) (px : 0 < x) :
    log y - log x ≤ (y - x) / x ∧ (y ≠ x → log y - log x < (y - x) / x) := by
  rw [← log_div py.ne' px.ne', sub_div, div_self px.ne']
  refine ⟨log_le_sub_one_of_pos (div_pos py px), ?_⟩
  intro ne; apply log_lt_sub_one_of_pos (div_pos py px); intro eq; apply ne
  simpa using (div_eq_iff px.ne').1 eq

private theorem split (d x R : ℝ) (pd : 0 < d) (px : 0 < x) (pr : 0 < R) :
    (∀ y, 0 < y → y < x + R → utility d y (x + R - y) ≤ utility d x R) ↔ R=d * x := by
  have compare (u v : ℝ) (pu : 0 < u) (pv : 0 < v) (vv : v=d * u) (y : ℝ)
      (py : 0 < y) (ry : y < u + v) (neq : y ≠ u) : utility d y (u + v - y) < utility d u v := by
    have a := (tangent py pu).2 neq; have b := (tangent (sub_pos.mpr ry) pv).1
    have h := mul_lt_mul_of_pos_right a pu; have k := mul_le_mul_of_nonneg_right b pv.le
    rw [div_mul_cancel₀ _ pu.ne'] at h; rw [div_mul_cancel₀ _ pv.ne'] at k; rw [vv] at k
    dsimp [utility]; by_contra! bad; rw [vv] at bad
    nlinarith only [h, k, mul_nonneg pu.le (sub_nonneg.mpr bad)]
  constructor
  · intro all; let u := (x + R) / (1 + d); have pu : 0 < u := div_pos (by linarith) (by linarith)
    have sum : u + d * u=x + R := by dsimp [u]; field_simp
    by_contra ne; have dif : x ≠ u := by intro e; rw [← e] at sum; apply ne; linarith only [sum]
    have z := compare u (d * u) pu (mul_pos pd pu) rfl x px (by linarith) dif
    have q := all u pu (by nlinarith [mul_pos pd pu]); rw [sum] at z
    rw [show x + R - x=R by ring] at z; rw [show x + R - u=d * u by linarith] at q; linarith
  · intro eq y py ry; rcases eq_or_ne y x with rfl|ne
    · simp
    · exact (compare x R px pr eq y py ry ne).le

/-- **Unique Nash and total-utility harvests.** Let $I$ be a nonempty finite set of $n$ users,
let $S>0$ be the initial stock and let $d_i>0$ be user $i$'s log-continuation weight. A harvest
profile $x$ is admissible when every $x_i>0$ and the remaining stock $S-\sum_i x_i$ is positive.
It is a Nash allocation when it is admissible and no user $i$ gains, in
$\log x_i + d_i\log(S-\sum_j x_j)$, by changing only its own harvest to some $y>0$ that keeps
the remaining stock positive. There is exactly one Nash allocation: user $i$ harvests $R/d_i$,
where $R=S/(1+\sum_i1/d_i)$ is the remaining stock. Over admissible profiles, total utility
$\sum_i\bigl(\log x_i + d_i\log(S-\sum_j x_j)\bigr)$ is maximised exactly at the profile giving
every user $g=S/(n+\sum_i d_i)$, which leaves $G=g\sum_i d_i$. With two or more users $R<G$:
the coordinated allocation leaves strictly more stock, even if the continuation weights differ.
These are one-season choices with a specified log continuation, not a claim about arbitrary
future policies.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.3.2, p. 82, concerns a shared resource
externality. The decentralized and coordinated log-harvest formulas are proved here. -/
theorem allocations {I : Type*} [Fintype I] [Nonempty I] (S : ℝ) (supply : 0 < S) (d : I → ℝ)
    (pos : ∀ i, 0 < d i) :
    let n : ℝ := Fintype.card I; let D := ∑ i, d i; let H := ∑ i, 1 / d i
    let R := S / (1 + H); let g := S / (n + D); let G := D * g
    let left := fun x : I → ℝ => S-∑ i, x i
    let ok := fun x => (∀ i, 0 < x i) ∧ 0 < left x
    let W := fun x => ∑ i, utility (d i) (x i) (left x)
    let E := fun x => ok x ∧ ∀ i y, 0 < y → y < x i + left x →
      utility (d i) y (x i + left x - y) ≤ utility (d i) (x i) (left x)
    (∀ x, E x ↔ ∀ i, x i=R / d i) ∧ left (fun i => R / d i)=R ∧ left (fun _ => g)=G ∧
      (∀ x, ok x → W x ≤ W (fun _ => g) ∧ (W x=W (fun _ => g) ↔ ∀ i, x i=g)) ∧
      (2 ≤ Fintype.card I → R < G) := by
  classical
  intro n D H R g G left ok W E
  have dn : 0 < D := sum_pos (fun i _ => pos i) univ_nonempty
  have hn : 0 < H := sum_pos (fun i _ => one_div_pos.mpr (pos i)) univ_nonempty
  have nn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := I)
  have pr : 0 < R := div_pos supply (by linarith)
  have pg : 0 < g := div_pos supply (by linarith)
  have gr : 0 < G := mul_pos dn pg
  have rlaw : R * (1 + H)=S := div_mul_cancel₀ _ (by linarith)
  have glaw : g * (n + D)=S := div_mul_cancel₀ _ (by linarith)
  have totaled t : (∑ i, t / d i)=t * H := by dsimp [H]; rw [mul_sum]; simp [div_eq_mul_inv]
  have remR : left (fun i => R / d i)=R := by dsimp [left]; rw [totaled]; linarith
  have remG : left (fun _ => g)=G := by dsimp [left, G]; simp; dsimp [n] at glaw; linarith
  refine ⟨?_, remR, remG, ?_, ?_⟩
  · intro x; constructor
    · rintro ⟨⟨feas, live⟩, all⟩
      have eq i := (split _ _ _ (pos i) (feas i) live).1 (all i)
      have form i : x i=left x / d i := (eq_div_iff (pos i).ne').2 (by linarith [eq i])
      have sum := sum_congr (s₁ := univ) rfl (fun i _ => form i); rw [totaled] at sum
      have h : left x=R := by
        apply mul_right_cancel₀ (by linarith : 1 + H ≠ 0)
        rw [rlaw]; dsimp [left] at sum ⊢; linarith
      intro i; rw [form, h]
    · intro eq; have vec : x=fun i => R / d i := funext eq; subst x
      dsimp only [E, ok]; rw [remR]
      refine ⟨⟨fun i => div_pos pr (pos i), pr⟩, ?_⟩; intro i
      apply (split _ _ _ (pos i) (div_pos pr (pos i)) pr).2
      field_simp [(pos i).ne']
  · intro x ⟨px, rx⟩; let t := left x
    have a i : (log (x i) - log g) * g ≤ x i - g := by
      have z := mul_le_mul_of_nonneg_right (tangent (px i) pg).1 pg.le
      rwa [div_mul_cancel₀ _ pg.ne'] at z
    have b := mul_le_mul_of_nonneg_right (tangent rx gr).1 gr.le; rw [div_mul_cancel₀ _ gr.ne'] at b
    have ws : (W x - W (fun _ => g)) * g=(∑ i, (log (x i) - log g) * g) + (log t - log G) * G := by
      have v : (log t - log G) * G=∑ i, (log t - log G) * d i * g := by
        rw [← sum_mul,← mul_sum]; dsimp only [G, D]; ring
      rw [v,← sum_add_distrib]; dsimp [W, utility]; rw [remG,← sum_sub_distrib, sum_mul]
      apply sum_congr rfl; intro i _; ring
    have z := sum_le_sum (s := (univ : Finset I)) (fun i _ => a i)
    have budget : (∑ i, (x i - g)) + t - G=0 := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; dsimp [t, left, G]; dsimp [n] at glaw; linarith
    have le : W x ≤ W (fun _ => g) := by
      by_contra! bad; change (log t - log G) * G ≤ t - G at b
      linarith only [b, z, ws, budget, mul_pos (sub_pos.mpr bad) pg]
    refine ⟨le,⟨?_, ?_⟩⟩
    · intro e i; by_contra dif
      have strict := mul_lt_mul_of_pos_right ((tangent (px i) pg).2 dif) pg
      rw [div_mul_cancel₀ _ pg.ne'] at strict
      have st := sum_lt_sum (fun j (_ : j ∈ univ) => a j) ⟨i, mem_univ _, strict⟩
      rw [e, sub_self, zero_mul] at ws; change (log t - log G) * G ≤ t - G at b
      linarith only [b, st, ws, budget]
    · intro eq; rw [show x=(fun _ => g) from funext eq]
  · intro many; have each i : 1 < D / d i := by
      apply (one_lt_div (pos i)).2
      have ⟨j, ne⟩ : ∃ j : I, j ≠ i := by
        by_contra! no; have e : (univ : Finset I)={i} := by ext k; simp [no k]
        have card := congrArg Finset.card e; simp at card; omega
      have v := sum_pos (s := univ.erase i) (fun k _ => pos k) ⟨j, by simpa using ne⟩
      have eq := sum_erase_add univ d (mem_univ i); change _=D at eq; linarith
    have z := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => each i)
    rw [sum_const, nsmul_eq_mul, mul_one, totaled] at z; change n < D * H at z
    dsimp [R, G, g]; rw [← mul_div_assoc, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [mul_pos supply (sub_pos.mpr z)]

end MathlibExt.GameTheory.CommonStockHarvest

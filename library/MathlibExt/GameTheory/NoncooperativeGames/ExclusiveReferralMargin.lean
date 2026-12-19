/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # An exclusive fee for a comparison sale -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ExclusiveReferralMargin

/-- **Profit on posting a retail price.** For real numbers $f$, $L$ and $p$ and a function
$S:\mathbb R\to\mathbb R$, the value is $p+(p-f)\,w$, where $w=1$ if $p<L$, $w=S(p)$ if
$L\le p<1$, and $w=S(1)/2$ if $p\ge1$ (and $p\ge L$).

It is meant to model a shop that sells to its own local customer at price $p\in[0,1]$ and
competes for one comparison customer, served by the cheaper shop with an equal split at ties,
paying its fee $f$ only on a comparison sale. There $S$ is the inclusive upper tail of the
rival's price law, which puts no mass below the floor $L$ and has no atom except possibly at one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
choices. The local demand and comparison-sale fee are specified here. -/
def profit (f L : ℝ) (S : ℝ → ℝ) (p : ℝ) :=
  p + (p - f) * (if p<L then 1 else if p<1 then S p else S 1 / 2)

-- Intended reading: with $u$ uniform on $[0,1]$, $a(u)$ and $b(u)$ are the random prices of
-- the tolled shop and of its rival, $A$ and $B$ are their upper tails on $[L,1]$, and `profit`
-- is a shop's expected profit against the rival's tail. No measure is built here.

/-- **Quote maps and best responses when one shop pays a referral fee.** Let $0<c<1$,
$L=(1+c)/2$, $A(p)=(1+c-p)/p$, $B(p)=(1-p)/(p-c)$, $a(u)=\min(1,(1+c)/(1+u))$ and
$b(u)=(1+cu)/(1+u)$. Write $\pi(f,M,S,p)$ for `profit f M S p`. Then:
- for $u\in[0,1]$: $a(u)$ and $b(u)$ lie in $[L,1]$, $a(u)=1$ exactly when $u\le c$, and
  $b(u)=1$ exactly when $u=0$;
- for $p\in[L,1]$ and $u\in[0,1]$: $p\le a(u)$ exactly when $u\le A(p)$, and $p\le b(u)$
  exactly when $u\le B(p)$;
- for $p\in[0,1]$: $\pi(c,L,B,p)\le1$, with equality exactly when $L\le p$; and
  $\pi(0,L,A,p)\le1+c$, with equality exactly when $L\le p<1$;
- for $p\in[L,1)$: $c(1-A(p))\le c(1-c)<c$;
- with $T(z)=(1-z)/z$: $\pi(0,1/2,T,p)\le1$ for every $p\in[0,1]$, and $\pi(0,1/2,T,1)=1$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies independent
randomization. The asymmetric quote laws and indirect gain are derived here. -/
theorem retail (c : ℝ) (charge : c ∈ Set.Ioo (0 : ℝ) 1) :
    let I := Set.Icc (0 : ℝ) 1; let L := (1 + c) / 2
    let A := fun p : ℝ => (1 + c - p) / p; let B := fun p : ℝ => (1 - p) / (p - c)
    let a := fun u : ℝ => min 1 ((1 + c) / (1 + u)); let b := fun u : ℝ => (1 + c * u) / (1 + u)
    (∀ u ∈ I, a u ∈ Set.Icc L 1 ∧ b u ∈ Set.Icc L 1 ∧ (a u=1 ↔ u≤c) ∧ (b u=1 ↔ u=0)) ∧
      (∀ p ∈ Set.Icc L 1,∀ u ∈ I, (p≤a u ↔ u≤A p) ∧ (p≤b u ↔ u≤B p)) ∧
      (∀ p ∈ I, profit c L B p≤1 ∧ (profit c L B p=1 ↔ L≤p) ∧
        profit 0 L A p≤1 + c ∧ (profit 0 L A p=1 + c ↔ L≤p ∧ p<1)) ∧
      (∀ p ∈ Set.Ico L 1, c * (1 - A p)≤c * (1 - c) ∧ c * (1 - c)<c) ∧
      (∀ p ∈ I, profit 0 (1 / 2) (fun z => (1 - z) / z) p≤1) ∧
      profit 0 (1 / 2) (fun z => (1 - z) / z) 1=1 := by
  intro I L A B a b; have cp := charge.1; have ch := charge.2
  have lp : 0<L := by dsimp [L]; linarith
  have cl : c<L := by dsimp [L]; linarith
  have lh : L<1 := by dsimp [L]; linarith
  have tails p (ip : p ∈ Set.Icc L 1) u (iu : u ∈ I) :
      (p≤a u ↔ u≤A p) ∧ (p≤b u ↔ u≤B p) := by
    have dp : 0<p := lp.trans_le ip.1
    have dk : 0<p - c := sub_pos.mpr (cl.trans_le ip.1)
    have du : 0<1 + u := by linarith [iu.1]
    dsimp [a, b, A, B]; rw [le_min_iff, le_div_iff₀ du, le_div_iff₀ dp,
      le_div_iff₀ du, le_div_iff₀ dk]; constructor <;> constructor <;> intro h <;>
      first | exact ⟨ip.2, by nlinarith only [h]⟩ | nlinarith only [h]
  have AL : A L=1 := (div_eq_iff (ne_of_gt lp)).2 (by dsimp [L]; ring)
  have BL : B L=1 := (div_eq_iff (sub_pos.mpr cl).ne').2 (by dsimp [L]; ring)
  have AH : A 1=c := by dsimp [A]; ring
  have BH : B 1=0 := by simp [B]
  refine ⟨?_, tails, ?_, ?_, ?_, ?_⟩
  · intro u iu; have l := tails L ⟨le_rfl, lh.le⟩ u iu
    have h := tails 1 ⟨lh.le, le_rfl⟩ u iu; rw [AL, BL] at l; rw [AH, BH] at h
    have au : a u≤1 := min_le_left ..
    have bu : b u≤1 := (div_le_one (by linarith [iu.1])).2 (by
      nlinarith only [mul_le_mul_of_nonneg_right ch.le iu.1])
    exact ⟨⟨l.1.mpr iu.2, au⟩,⟨l.2.mpr iu.2, bu⟩, by rw [le_antisymm_iff]; tauto,
      by rw [le_antisymm_iff]; grind [iu.1]⟩
  · intro p ip; by_cases low : p<L
    · dsimp [profit]; simp only [low,↓reduceIte, sub_zero, mul_one]; dsimp [L] at low ⊢; grind
    · by_cases top : p<1
      · dsimp [profit]; simp only [low, top,↓reduceIte, sub_zero]
        have v : 0<p - c := by linarith
        have e : (p - c) * B p=1 - p := by dsimp [B]; field_simp
        have pos : 0<p := by linarith
        have f : p * A p=1 + c - p := by dsimp [A]; field_simp
        rw [e, f]; grind
      · have e : p=1 := le_antisymm ip.2 (by linarith); subst p
        dsimp [profit]; simp only [low, lt_irrefl,↓reduceIte, BH, AH]; grind
  · intro p ip; have dp := lp.trans_le ip.1; have le : c≤A p := (le_div_iff₀ dp).2 (by
      nlinarith only [ip.2.le, mul_le_mul_of_nonneg_left ip.2.le cp.le])
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left le cp.le, sq_pos_of_pos cp]
  · intro p ip; dsimp [profit]; split_ifs with l h
    · linarith
    · have v : 0<p := by linarith
      field_simp; nlinarith
    · have e : p=1 := le_antisymm ip.2 (by linarith); subst p; norm_num
  · norm_num [profit]

end MathlibExt.GameTheory.ExclusiveReferralMargin

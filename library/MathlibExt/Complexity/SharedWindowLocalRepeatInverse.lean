/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Three local repeat frequencies calibrate an unknown circular deck and its shared cut.**
A circular deck has $n$ distinct positions. Each cut specifies a window of $k$ consecutive
sites, with $1\le k<n$. In a pair or triple of draws, with probability $r$ strictly between
zero and one use one common uniform cut; otherwise use independent uniform cuts. Given the
mode and cuts, sample each site independently and uniformly with replacement in its window.
Read the pair coincidence frequency $u$, its excess $d$ above the probability that the
second site is the clockwise successor of the first, and the triple coincidence frequency.
For any candidate width $y\ge1$ the first two readings fit exactly if $dy<u$ and $uy<1$:
they then force the deck size $(1-dy^2)/(u-dy)$ and reuse chance $dy^2$. If only integer
decks are allowed, keep integer widths with integer inferred size. Among all these fits
the triple coincidence is strictly decreasing in width. Thus the three reported numbers
determine even the unknown deck size, as well as the width and the chance of reuse. The
algebra holds also for real sizes on the indicated ranges.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The three-reading deck and cut calibration is derived here. -/
theorem shared_window_local_repeat_inverse (n k r : ℝ) (pk : 1 ≤ k) (kn : k < n)
    (pr : r ∈ Ioo (0 : ℝ) 1) :
    let pair := fun n k r : ℝ => (1-r)/n+r/k
    let neighbor := fun n k r : ℝ => (1-r)/n+r*(k-1)/k^2
    let triple := fun n k r : ℝ => (1-r)/n^2+r/k^2
    let u := pair n k r; let d := u-neighbor n k r
    let fit := fun N K R : ℝ => 1≤K ∧ K<N ∧ R∈Ioo (0 : ℝ) 1 ∧
      pair N K R=u ∧ pair N K R-neighbor N K R=d
    (∀ N K R,fit N K R ↔ 1≤K ∧ d*K<u ∧ u*K<1 ∧ N=(1-d*K^2)/(u-d*K) ∧ R=d*K^2) ∧
      (∀ N K R M L S,fit N K R → fit M L S → K<L → triple M L S<triple N K R) ∧
      ∀ N K R,fit N K R → (triple N K R=triple n k r ↔ N=n ∧ K=k ∧ R=r) := by
  intro pair neighbor triple u d fit
  have posk : 0<k := lt_of_lt_of_le zero_lt_one pk
  have delta N K R (nz : K≠0) : pair N K R-neighbor N K R=R/K^2 := by
    dsimp only [pair,neighbor]; field_simp [nz]; ring
  have dd : d=r/k^2 := delta _ _ _ posk.ne'; have pd : 0<d := dd ▸ div_pos pr.1 (sq_pos_of_pos posk)
  have rule N K R : fit N K R ↔ 1≤K ∧ d*K<u ∧ u*K<1 ∧ N=(1-d*K^2)/(u-d*K) ∧ R=d*K^2 := by
    constructor
    · rintro ⟨kl,lt,rr,a,b⟩; have pK := lt_of_lt_of_le zero_lt_one kl; have pN := pK.trans lt
      rw [delta _ _ _ pK.ne'] at b; have rd := (div_eq_iff (pow_ne_zero 2 pK.ne')).mp b
      have exactK : R/K=d*K := (div_eq_iff pK.ne').mpr (by linear_combination rd)
      dsimp only [pair] at a; rw [exactK] at a
      have nz := div_pos (sub_pos.mpr rr.2) pN; have lower : d*K<u := by linarith only [nz,a]
      have e : (u-d*K)*N=1-R := (eq_div_iff pN.ne').mp (by linarith only [a] : u-d*K=(1-R)/N)
      have uk : u*K<1 := by nlinarith only [e,rd,mul_pos (sub_pos.mpr lt) (sub_pos.mpr lower)]
      exact ⟨kl,lower,uk,(eq_div_iff (sub_pos.mpr lower).ne').mpr (by linear_combination e-rd),rd⟩
    · rintro ⟨kl,lo,hi,Nv,rfl⟩; have pK := lt_of_lt_of_le zero_lt_one kl
      have z := (eq_div_iff (sub_pos.mpr lo).ne').mp Nv
      have cut : K<N := lt_of_mul_lt_mul_right (a:=u-d*K)
        (by nlinarith only [z,hi]) (sub_pos.mpr lo).le
      have pN := pK.trans cut
      have cap : d*K^2<1 := by nlinarith only [hi,mul_pos pK (sub_pos.mpr lo)]
      refine ⟨kl,cut,⟨mul_pos pd (sq_pos_of_pos pK),cap⟩,?_,?_⟩
      · have zN : (1-d*K^2)/N=u-d*K := (div_eq_iff pN.ne').mpr (by linear_combination -z)
        have zK : d*K^2/K=d*K := (div_eq_iff pK.ne').mpr (by ring)
        dsimp only [pair]; rw [zN,zK]; ring
      · rw [delta _ _ _ pK.ne']; field_simp [pK.ne']
  have val N K R (h : fit N K R) : triple N K R=d+(u-d*K)^2/(1-d*K^2) := by
    obtain ⟨kl,l,_,nv,rv⟩ := (rule ..).mp h; have pK := lt_of_lt_of_le zero_lt_one kl
    have pos := sub_pos.mpr h.2.2.1.2; rw [rv] at pos; dsimp only [triple]; rw [nv,rv]
    field_simp [pK.ne',pos.ne',(sub_pos.mpr l).ne']; ring
  have dec N K R M L S (h : fit N K R) (g : fit M L S) (lt : K<L) : triple M L S<triple N K R := by
    obtain ⟨_,h1,h2,_,hr⟩ := (rule ..).mp h; obtain ⟨_,g1,g2,_,gr⟩ := (rule ..).mp g
    rw [val _ _ _ h,val _ _ _ g]; apply (add_lt_add_iff_left d).mpr
    apply (div_lt_div_iff₀ (gr ▸ sub_pos.mpr g.2.2.1.2) (hr ▸ sub_pos.mpr h.2.2.1.2)).mpr
    nlinarith only [mul_pos (mul_pos pd (sub_pos.mpr lt)) (add_pos
      (mul_pos (sub_pos.mpr h1) (sub_pos.mpr g2)) (mul_pos (sub_pos.mpr g1) (sub_pos.mpr h2)))]
  refine ⟨rule,dec,?_⟩; intro N K R h; constructor
  · intro e; have g : fit n k r := ⟨pk,kn,pr,rfl,rfl⟩
    rcases lt_trichotomy K k with lt|eq|lt
    · exact ((dec _ _ _ _ _ _ h g lt).ne e.symm).elim
    · subst K; have x := (rule ..).mp h; have y := (rule ..).mp g
      exact ⟨x.2.2.2.1.trans y.2.2.2.1.symm,rfl,x.2.2.2.2.trans y.2.2.2.2.symm⟩
    · exact ((dec _ _ _ _ _ _ g h lt).ne e).elim
  · rintro ⟨rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability

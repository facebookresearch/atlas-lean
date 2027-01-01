/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Four no-hit readings separate finite-population depletion from an affine detector.**
Among $N$ units let $K>1$ be marked. At each sample size choose a uniformly random
subset of that size without replacement. At sizes $t$ through
$t+3$, observe an unknown floor plus a positive gain times the chance of drawing only
unmarked units. Assume more than $t+3$ units are unmarked. If $d_i$ are consecutive
decreases in readings, $u=1-d_1/d_0$ and $v=1-d_2/d_1$, then $N-t-1=v/(v-u)$ and
$K-1=u(N-t-1)$. Thus both counts and both detector parameters are identifiable. The
formula uses the finite-population product and also holds for real admissible counts.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31, p. 239, relates uniform fixed-size subsets to prefixes of
a random ordering. Joint recovery of marked count, population size and affine detector
parameters from no-hit readings is proved here. -/
theorem four_pool_finite_hit_inverse (t : ℕ) (N K f g : ℝ) (marks : 1 < K)
    (room : (t : ℝ) + 3 < N - K) (gain : 0 < g) :
    let S := fun (n k : ℝ) (i : ℕ) => ∏ j∈range i,((n-k-j)/(n-j))
    let T := fun n k a b i => a+b*S n k i
    let y := fun i => T N K f g (t+i)
    let d := fun i => y i-y (i+1)
    let u := 1-d 1/d 0; let v := 1-d 2/d 1
    let n := t+1+v/(v-u); let k := 1+u*(n-t-1)
    let b := d 0*(n-t)/(S n k t*k); let a := y 0-b*S n k t
    0<u ∧ u<v ∧ n=N ∧ k=K ∧ b=g ∧ a=f ∧ ∀ M L F G,1<L → (t:ℝ)+3<M-L → 0<G →
      ((∀ i≤3,T M L F G (t+i)=y i) ↔ M=N ∧ L=K ∧ F=f ∧ G=g) := by
  intro S T y d u v n k b a
  have formulas M L F G (ml : 1<L) (rm : (t:ℝ)+3<M-L) (pg : 0<G) :
      let Y := fun i => T M L F G (t+i); let D := fun i => Y i-Y (i+1)
      let U := 1-D 1/D 0; let V := 1-D 2/D 1
      0<U ∧ U<V ∧ (t:ℝ)+1+V/(V-U)=M ∧ 1+U*(M-t-1)=L ∧
        D 0*(M-t)/(S M L t*L)=G ∧ Y 0-G*S M L t=F := by
    intro Y D U V
    have pk : 0<L := by linarith only [ml]
    have pos i (hi : i≤t+3) : 0<S M L i := by
      apply prod_pos; intro j hj
      have v : (j:ℝ)<t+3 := by exact_mod_cast (mem_range.mp hj).trans_le hi
      exact div_pos (by linarith only [v,rm]) (by linarith only [v,rm,ml])
    have next i : S M L (i+1)=S M L i*((M-L-i)/(M-i)) := prod_range_succ ..
    have delta i (hi : i≤2) : D i=G*S M L (t+i)*L/(M-(t+i)) := by
      have m : (i:ℝ)≤2 := by exact_mod_cast hi
      have denom : 0<M-(t+i) := by linarith only [m,rm,ml]
      dsimp only [D,Y,T]; rw [←Nat.add_assoc,next,Nat.cast_add]; field_simp [denom.ne']; ring
    have approx i (hi : i≤1) : 1-D (i+1)/D i=(L-1)/(M-(t+i)-1) := by
      have m : (i:ℝ)≤1 := by exact_mod_cast hi
      have h1 : 0<M-(t+i) := by linarith only [m,rm,ml]
      have h2 : 0<M-(t+i+1) := by linarith only [m,rm,ml]
      have h3 : 0<M-(t+i)-1 := by linarith only [m,rm,ml]
      rw [delta _ (by omega),delta _ (by omega),←Nat.add_assoc,next,Nat.cast_succ,Nat.cast_add]
      rw [show (t:ℝ)+(i+1)=t+i+1 by ring]; field_simp [h1.ne',h2.ne',h3.ne',pg.ne',pk.ne',
        (pos (t+i) (by omega)).ne']; ring
    have m0 : U=(L-1)/(M-t-1) := by simpa only [Nat.cast_zero,add_zero] using approx 0 (by decide)
    have m1 : V=(L-1)/(M-t-2) := by
      have w := approx 1 (by decide); rw [Nat.cast_one,show M-(t+1)-1=M-t-2 by ring] at w; exact w
    have a0 : 0<M-t-1 := by linarith only [rm,ml]
    have a1 : 0<M-t-2 := by linarith only [rm,ml]
    have pu : 0<U := m0 ▸ div_pos (sub_pos.mpr ml) a0
    have lt : U<V := by rw [m0,m1]; apply (div_lt_div_iff₀ a0 a1).mpr; nlinarith only [ml]
    have x : V/(V-U)=M-t-1 := by
      apply (div_eq_iff (sub_pos.mpr lt).ne').mpr; rw [m0,m1]; field_simp [a0.ne',a1.ne']; ring
    refine ⟨pu,lt,by linarith only [x],?_,?_,?_⟩
    · rw [m0]; field_simp [a0.ne']; ring
    · have z := delta 0 (by decide); simp only [Nat.cast_zero,add_zero] at z
      rw [z]; field_simp [(by linarith only [rm,ml] : M-(t:ℝ)≠0),(pos t (by omega)).ne',pk.ne']
    · dsimp only [Y,T]; rw [Nat.add_zero]; ring
  obtain ⟨pu,uv,nn,kk,bb,aa⟩ := formulas N K f g marks room gain
  change n=N at nn; have kn : k=K := by dsimp only [k]; rw [nn]; exact kk
  have bg : b=g := by dsimp only [b]; rw [nn,kn]; exact bb
  have af : a=f := by dsimp only [a]; rw [nn,kn,bg]; exact aa
  refine ⟨pu,uv,nn,kn,bg,af,fun M L F G ml rm pg => ⟨?_,?_⟩⟩
  · intro fit; obtain ⟨_,_,m',l',g',f'⟩ := formulas M L F G ml rm pg
    simp only [fit 0 (by decide),fit 1 (by decide),fit 2 (by decide),
      fit 3 (by decide)] at m' l' g' f'
    change n=M at m'; have mn := m'.symm.trans nn; rw [mn] at l' g' f'
    change 1+u*(N-t-1)=L at l'; have lk := l'.symm.trans kk; rw [lk] at g' f'
    have gg := g'.symm.trans bb; rw [gg] at f'; exact ⟨mn,lk,f'.symm.trans aa,gg⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; exact fun _ _ => rfl

end MathlibExt.Probability

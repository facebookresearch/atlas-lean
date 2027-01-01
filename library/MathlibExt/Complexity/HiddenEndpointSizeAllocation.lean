/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Polynomial

/-- **Five split-extreme readings recover a total panel size but leave its integer splits.**
Two panels initially have positive integer sizes $a<b$. Assign all extra positions to one
panel, choosing the first with a fixed unknown probability $0<p<1$. Conditional on that
allocation, the extremes form a uniform ordered pair of distinct positions. The meter reports
the exact probability of opposite panel labels, averaged over the allocation and the pair,
with positive unknown gain and unrestricted real background. The gain $g$ in the formula
absorbs the factor two for the two orders. From extra counts zero through four, recover
the total size, background, numerator slope and the distance $h=ab/[a+(b-a)p]$ from zero to
the zero of the signal numerator. A proposed positive
integer split $A<B$ of that total fits exactly when $A<h<B$, with exactly one gain and
allocation probability.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent draws on a finite space
with positive masses. The panel-size and hidden allocation classification is proved here. -/
theorem hidden_endpoint_size_allocation :
    let m := fun (a b : ℕ) (p : ℝ) => a+(b-a:ℝ)*p
    let R := fun (a b : ℕ) (p g f x : ℝ) => f+g*((a:ℝ)*b+m a b p*x)/
      ((a+b+x)*(a+b+x-1))
    ∀ (a b : ℕ) (p g f : ℝ),0<a → a<b → p∈Ioo (0:ℝ) 1 → 0<g →
      let h := (a:ℝ)*b/m a b p
      (∀ (A B : ℕ) (P G F : ℝ),0<A → A<B → P∈Ioo (0:ℝ) 1 → 0<G →
        ((∀ k : Fin 5,R a b p g f k.val=R A B P G F k.val) ↔
          a+b=A+B ∧ f=F ∧ g*m a b p=G*m A B P ∧ h=(A:ℝ)*B/m A B P)) ∧
        ∀ A B : ℕ,0<A → A<B → a+b=A+B →
          ((∃ P G : ℝ,P∈Ioo (0:ℝ) 1 ∧ 0<G ∧ ∀ k : Fin 5,R a b p g f k.val=R A B P G f k.val) ↔
            (A:ℝ)<h ∧ h<B) := by
  intro m R a b p g f pa ab pp pg h
  have interior (a b : ℕ) (p : ℝ) (ab : a<b) (pp : p∈Ioo (0:ℝ) 1) :
      (a:ℝ)<m a b p ∧ m a b p<b := by
    have e : (a:ℝ)<b := by exact_mod_cast ab
    dsimp only [m]; constructor
    · linarith only [mul_pos (sub_pos.mpr e) pp.1]
    · nlinarith only [mul_pos (sub_pos.mpr e) (sub_pos.mpr pp.2)]
  have hit (a b : ℕ) (p : ℝ) (pa : 0<a) (ab : a<b) (pp : p∈Ioo (0:ℝ) 1) :
      (a:ℝ)<(a:ℝ)*b/m a b p ∧ (a:ℝ)*b/m a b p<b := by
    obtain ⟨l,u⟩ := interior a b p ab pp; have pos : 0<(a:ℝ) := by exact_mod_cast pa
    have mpos := pos.trans l; have bpos := mpos.trans u
    exact ⟨(lt_div_iff₀ mpos).mpr (mul_lt_mul_of_pos_left u pos),
      (div_lt_iff₀ mpos).mpr (by nlinarith only [mul_lt_mul_of_pos_right l bpos])⟩
  have ph : 0<h := (by exact_mod_cast pa : (0:ℝ)<a) |>.trans (hit a b p pa ab pp).1
  have recover (A B : ℕ) (P G F : ℝ) (pA : 0<A) (AB : A<B) (pP : P∈Ioo (0:ℝ) 1) (pG : 0<G) :
      (∀ k : Fin 5,R a b p g f k.val=R A B P G F k.val) ↔
        a+b=A+B ∧ f=F ∧ g*m a b p=G*m A B P ∧ h=(A:ℝ)*B/m A B P := by
    let N : ℝ := a+b; let M : ℝ := A+B; let U := g*m a b p; let V := G*m A B P
    let K := (A:ℝ)*B/m A B P; let L := fun n x : ℝ => (n+x)*(n+x-1)
    have pos : 0<m a b p := (by exact_mod_cast pa : (0:ℝ)<a) |>.trans (interior _ _ _ ab pp).1
    have Pos : 0<m A B P := (by exact_mod_cast pA : (0:ℝ)<A) |>.trans (interior _ _ _ AB pP).1
    have pu : 0<U := mul_pos pg pos; have pV := mul_pos pG Pos
    have ref : U*h=g*((a:ℝ)*b) := by dsimp only [U,h]; field_simp [pos.ne']
    have Ref : V*K=G*((A:ℝ)*B) := by dsimp only [V,K]; field_simp [Pos.ne']
    have sl : 1<N := by change (1:ℝ)<(a:ℝ)+b; exact_mod_cast (show 1<a+b by omega)
    have sr : 1<M := by change (1:ℝ)<(A:ℝ)+B; exact_mod_cast (show 1<A+B by omega)
    have good n x (pn : 1<n) (hx : 0≤x) : 0<L n x := mul_pos (by linarith only [pn,hx])
      (by linarith only [pn,hx])
    have rep x : R a b p g f x=f+U*(h+x)/(L N x) := by
      dsimp only [R,L,N]; rw [mul_add U,ref]; dsimp only [U]; ring
    have Rep x : R A B P G F x=F+V*(K+x)/(L M x) := by
      dsimp only [R,L,M]; rw [mul_add V,Ref]; dsimp only [V]; ring
    constructor
    · intro e; let Q := fun x : ℝ => (f-F)*L N x*L M x+U*(h+x)*L M x-V*(K+x)*L N x
      have zero (k : Fin 5) : Q k.val=0 := by
        have v := e k; rw [rep,Rep] at v; have nx := good N k.val sl (by positivity)
        have mx := good M k.val sr (by positivity)
        field_simp [nx.ne',mx.ne'] at v; dsimp only [Q]; linear_combination v
      have poly (x : ℝ) : Q x=0 := by
        let l := fun (n : ℝ) => (C n+X)*(C n+X-1 : ℝ[X])
        let q : ℝ[X] := C (f-F)*l N*l M+C U*(C h+X)*l M-C V*(C K+X)*l N
        have ev (x : ℝ) : q.eval x=Q x := by simp [q,l,Q,L]
        have deg : q.natDegree≤4 := by dsimp only [q,l]; compute_degree
        let val := fun i : Fin 5 => (i.val : ℝ)
        have inj : Function.Injective val := by
          intro i j t; apply Fin.ext; change (i.val : ℝ)=(j.val : ℝ) at t; exact_mod_cast t
        have card : q.natDegree<Fintype.card (Fin 5) := by
          simpa only [Fintype.card_fin] using Nat.lt_succ_of_le deg
        have e := eq_zero_of_natDegree_lt_card_of_eval_eq_zero q inj
          (fun i => (ev _).trans (zero i)) card
        rw [←ev,e,eval_zero]
      have l n : L n (-n)=0 := by dsimp only [L]; ring
      have below : h<N := by
        have v := (hit _ _ _ pa ab pp).2; change h<(b:ℝ) at v
        have pos : 0<(a:ℝ) := by exact_mod_cast pa
        dsimp only [N]; linarith only [v,pos]
      have Below : K<M := by
        have v := (hit _ _ _ pA AB pP).2; change K<(B:ℝ) at v
        have pos : 0<(A:ℝ) := by exact_mod_cast pA
        dsimp only [M]; linarith only [v,pos]
      have NM : N=M := by
        rcases lt_trichotomy N M with lt|eq|gt
        · have z := poly (-M); dsimp only [Q] at z; rw [l] at z
          have nz : L N (-M)≠0 := by
            dsimp only [L]; exact mul_ne_zero (by linarith only [lt]) (by linarith only [lt])
          have ne := mul_ne_zero (mul_ne_zero pV.ne' (by linarith only [Below] : K+-M≠0)) nz
          exact (ne (by linarith only [z])).elim
        · exact eq
        · have z := poly (-N); dsimp only [Q] at z; rw [l] at z
          have nz : L M (-N)≠0 := by
            dsimp only [L]; exact mul_ne_zero (by linarith only [gt]) (by linarith only [gt])
          have ne := mul_ne_zero (mul_ne_zero pu.ne' (by linarith only [below] : h+-N≠0)) nz
          exact (ne (by linarith only [z])).elim
      have clean x (px : 0≤x) : (f-F)*L M x+U*(h+x)-V*(K+x)=0 := by
        have v := poly x; dsimp only [Q] at v; rw [NM] at v
        exact (mul_eq_zero.mp (show
          ((f-F)*L M x+U*(h+x)-V*(K+x))*L M x=0 by linear_combination v)).resolve_right
            (good _ _ sr px).ne'
      have l := clean 0 le_rfl; have q := clean 1 zero_le_one; have u := clean 2 (by norm_num)
      dsimp only [L] at l q u; have eq : f=F := by linear_combination (u-2*q+l)/2
      subst F; have uv : U=V := by linear_combination q-l
      have hk : h=K := mul_left_cancel₀ pu.ne' (show U*h=U*K by rw [←uv] at l; linear_combination l)
      refine ⟨?_,rfl,uv,hk⟩; dsimp only [N,M] at NM; exact_mod_cast NM
    · rintro ⟨size,rfl,slope,root⟩ k; have eq : N=M := by dsimp only [N,M]; exact_mod_cast size
      rw [rep,Rep,eq,show U=V from slope,root]
  refine ⟨recover,?_⟩; intro A B pA AB size; constructor
  · rintro ⟨P,G,q,pg',ok⟩; have e := ((recover _ _ _ _ _ pA AB q pg').mp ok).2.2.2
    rw [e]; exact hit A B P pA AB q
  · rintro ⟨l,u⟩; let v := (A:ℝ)*B/h; have pA' : 0<(A:ℝ) := by exact_mod_cast pA
    have gap : 0<(B:ℝ)-A := sub_pos.mpr (by exact_mod_cast AB)
    have lv : (A:ℝ)<v := (lt_div_iff₀ ph).mpr (mul_lt_mul_of_pos_left u pA')
    have pB' : 0<(B:ℝ) := pA'.trans (by exact_mod_cast AB)
    have vu : v<B := (div_lt_iff₀ ph).mpr (by nlinarith only [mul_lt_mul_of_pos_right l pB'])
    let P := (v-A)/(B-A:ℝ); let G := g*m a b p/v
    have pm : 0<m a b p := (by exact_mod_cast pa : (0:ℝ)<a) |>.trans (interior _ _ _ ab pp).1
    have mv : m A B P=v := by dsimp only [m,P]; field_simp [gap.ne']; ring
    have pP : P∈Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr lv) gap,(div_lt_one gap).mpr
      (by linarith only [vu])⟩
    have gP : 0<G := div_pos (mul_pos pg pm) (pA'.trans lv)
    refine ⟨P,G,pP,gP,(recover _ _ _ _ _ pA AB pP gP).mpr ⟨size,rfl,?_,?_⟩⟩
    · rw [mv]; exact (div_mul_cancel₀ _ (pA'.trans lv).ne').symm
    · rw [mv]; apply (eq_div_iff (pA'.trans lv).ne').mpr; dsimp only [v]; field_simp [ph.ne']

end MathlibExt.Probability

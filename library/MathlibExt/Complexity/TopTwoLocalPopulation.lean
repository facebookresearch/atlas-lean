/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Top-two readings on an interior band

Auction reading of `top_two_local_population` (not formalized here). Let a finite positive
bidder count have probability generating polynomial $P$, and let the bids be iid given the count,
with the same bid distribution for every count.
In the quantile coordinate $u$ of a cutoff bid, the probability that no bid exceeds the cutoff is
$P(u)$ and the probability that exactly one does is $(1-u)P'(u)$; these are the two readings.
A rival model may recalibrate $u$ by an unknown differentiable map $f$. The first part of the
theorem says that agreement of both readings on a nonempty open band forces the two count
polynomials to coincide and $f$ to be the identity on the band. The second part shows that once
empty auctions are allowed this fails: independent no-shows among $d \ge 2$ potential bidders give
the same two readings as an affine recalibration of the rival bid scale, with an arbitrarily small
probability of an empty auction.
-/

@[expose] public section
namespace MathlibExt.Probability
open Set Polynomial Filter Topology

/-- **Two polynomial readings on an interior band determine the polynomial and the map.**
Let $P, Q$ be real polynomials with $P(0) = Q(0) = 0$ and $P, Q > 0$ on $(0,1)$. Let $a < b$ with
$(a,b) \subseteq (0,1)$, and let $f : \mathbb{R} \to \mathbb{R}$ be differentiable on $(a,b)$ with
$f(x) \in (0,1)$ and $Q'(f(x)) \neq 0$ for every $x \in (a,b)$. If $P(x) = Q(f(x))$ and
$(1-x)P'(x) = (1-f(x))Q'(f(x))$ for every $x \in (a,b)$, then $P = Q$ and $f(x) = x$ on $(a,b)$.
Moreover, for every integer $d \ge 2$ and every $\varepsilon > 0$ there is $c \in (0,1)$ such
that, with $L(x) = 1 - c + cx$, $P = L^d$ and $Q = X^d$: $0 < P(0) < \varepsilon$, $P \neq Q$, and
for every $x \in (0,1)$, $x < L(x) < 1$, $P(x) = Q(L(x))$ and $(1-x)P'(x) = (1-L(x))Q'(L(x))$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, for iid draws, the setting of the auction reading
in the module docstring. The identification and the construction are derived here. -/
theorem top_two_local_population :
    let read := fun (P : ℝ[X]) (x : ℝ) => (P.eval x,(1-x)*P.derivative.eval x)
    (∀ (P Q : ℝ[X]) (a b : ℝ) (f : ℝ → ℝ),a<b → Ioo a b⊆Ioo (0:ℝ) 1 →
      MapsTo f (Ioo a b) (Ioo (0:ℝ) 1) → DifferentiableOn ℝ f (Ioo a b) →
      P.eval 0=0 → Q.eval 0=0 → (∀ x∈Ioo (0:ℝ) 1,0<P.eval x ∧ 0<Q.eval x) →
      (∀ x∈Ioo a b,Q.derivative.eval (f x)≠0) → (∀ x∈Ioo a b,read P x=read Q (f x)) →
        P=Q ∧ EqOn f id (Ioo a b)) ∧
      ∀ n : ℕ,∀ ε>0,∃ c∈Ioo (0:ℝ) 1,let d := n+2; let Q := (X:ℝ[X])^d
        let L := C (1-c)+C c*X; let P := L^d
        0<P.eval 0 ∧ P.eval 0<ε ∧ P≠Q ∧ ∀ x∈Ioo (0:ℝ) 1,
          x<L.eval x ∧ L.eval x<1 ∧ read P x=read Q (L.eval x) := by
  classical
  intro read; constructor
  · intro P Q a b f ab band ran diff p0 q0 pos dq obs
    let S := Ioo a b; let h := fun x => (1-f x)/(1-x)
    have atf x (hx : x∈S) := (diff x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
    have slope x (hx : x∈S) : (1-x)*deriv f x=1-f x := by
      have h1 : (fun x => Q.eval (f x)) =ᶠ[𝓝 x] fun x => P.eval x := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy; exact (congrArg Prod.fst (obs y hy)).symm
      have d := ((Q.hasDerivAt (f x)).comp x (atf x hx).hasDerivAt).deriv
      change deriv (fun x => Q.eval (f x)) x=_ at d
      rw [h1.deriv_eq,P.deriv] at d
      have eq : (1-x)*P.derivative.eval x=(1-f x)*Q.derivative.eval (f x) :=
        congrArg Prod.snd (obs x hx)
      apply mul_right_cancel₀ (dq x hx); rw [d] at eq; linarith only [eq]
    have flat x (hx : x∈S) : HasDerivAt h 0 x := by
      have z := ((atf x hx).hasDerivAt.const_sub 1).div
        ((hasDerivAt_id x).const_sub 1) (sub_pos.mpr (band hx).2).ne'
      convert z using 1
      · rfl
      · have := slope x hx; dsimp
        rw [show -deriv f x*(1-x)-(1-f x)* -1=0 by linarith only [this],zero_div]
    let m := (a+b)/2; have hm : m∈S := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
    let c := h m; have cp : 0<c := div_pos (sub_pos.mpr (ran hm).2) (sub_pos.mpr (band hm).2)
    have constant x (hx : x∈S) : h x=c := by
      apply (convex_Ioo a b : Convex ℝ (Ioo a b)).is_const_of_fderivWithin_eq_zero
        (𝕜:=ℝ) (x:=x) (y:=m) _ _ hx hm
      · exact fun z hz => (flat z hz).differentiableAt.differentiableWithinAt
      · intro z hz; rw [fderivWithin_of_isOpen isOpen_Ioo hz,(flat z hz).hasFDerivAt.fderiv]; simp
    have line x (hx : x∈S) : f x=1-c+c*x := by
      have q := (div_eq_iff (sub_pos.mpr (band hx).2).ne').mp (constant x hx); linarith only [q]
    let L : ℝ[X] := C (1-c)+C c*X
    have poly : P=Q.comp L := by
      apply Polynomial.eq_of_infinite_eval_eq; apply (Ioo_infinite ab).mono
      intro x hx; change P.eval x=(Q.comp L).eval x
      rw [eval_comp]; have e := congrArg Prod.fst (obs x hx); change P.eval x=Q.eval (f x) at e
      simpa only [line x hx,L,eval_add,eval_mul,eval_C,eval_X] using e
    have all x : P.eval x=Q.eval (1-c+c*x) := by conv_lhs => rw [poly]; simp [L]
    have scale : c=1 := by
      rcases lt_trichotomy c 1 with lt|eq|gt
      · have eq := all 0; rw [mul_zero,add_zero,p0] at eq
        exact False.elim ((pos (1-c) ⟨sub_pos.mpr lt,by linarith⟩).2.ne' eq.symm)
      · exact eq
      · let x := (c-1)/c
        have px : x∈Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr gt) cp,(div_lt_one cp).mpr (by linarith)⟩
        have e := all x; rw [show 1-c+c*x=0 by dsimp [x]; field_simp; ring,q0] at e
        exact False.elim ((pos x px).1.ne' e)
    refine ⟨Polynomial.funext fun x => by simpa [scale] using all x,fun x hx => ?_⟩
    simpa [scale] using line x hx
  · intro n ε pe; let s := min ε 1/2; have ps : 0<s := half_pos (lt_min pe zero_lt_one)
    have p1 : s<1 := (half_lt_self (lt_min pe zero_lt_one)).trans_le (min_le_right ..)
    have pε : s<ε := (half_lt_self (lt_min pe zero_lt_one)).trans_le (min_le_left ..)
    refine ⟨1-s,⟨sub_pos.mpr p1,by linarith⟩,?_⟩; intro d Q L P
    have lx x : L.eval x=s+(1-s)*x := by simp [L]
    have v0 : P.eval 0=s^d := by simp [P,lx]
    have nil : Q.eval 0=0 := by simp [Q,d]
    have sp := pow_pos ps d
    have cap := pow_le_pow_of_le_one ps.le p1.le (show 1≤d by dsimp [d]; omega)
    refine ⟨v0 ▸ sp,v0 ▸ cap.trans_lt (by simpa using pε),?_,?_⟩
    · intro e; rw [e,nil] at v0; exact sp.ne' v0.symm
    · intro x hx; rw [lx]; have b := mul_pos ps (sub_pos.mpr hx.2)
      refine ⟨by linarith only [b],
        by nlinarith only [mul_pos (sub_pos.mpr p1) (sub_pos.mpr hx.2)],?_⟩
      dsimp only [read,P,Q]; simp [derivative_pow,L]; ring

end MathlibExt.Probability

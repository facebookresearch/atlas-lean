/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic

/-! # Identifying a permutation from the endpoint of two lazy ticks -/

@[expose] public section
namespace LazyTick

/-- **Two lazy ticks have one named endpoint distribution per start.**
At state $i$ an independent trial advances along $f$ with probability $p_i$;
otherwise it holds. The next trial uses the rate at its own current state.
The register adds the two-hold, one-advance and two-advance masses at their
respective destinations. It is defined even when destinations coincide.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic state updates. The two-tick register is local. Defined here. -/
noncomputable def row {I : Type*} [DecidableEq I] (f : I → I) (p : I → ℝ) (i j : I) : ℝ :=
  (if j=i then (1-p i)^2 else 0)+(if j=f i then p i*(2-p i-p (f i)) else 0)+
  (if j=f (f i) then p i*p (f i) else 0)

private theorem neq {I : Type*} (f : Equiv.Perm I) (long : ∀ i, f (f i) ≠ i) (i : I) :
    f i≠i ∧ f (f i)≠f i := by
  have h : f i≠i := by intro e; exact long i (by rw [e,e])
  exact ⟨h,fun e => h (f.injective e)⟩

private theorem support {I : Type*} [DecidableEq I] (f : Equiv.Perm I) (p : I → ℝ)
    (rates : ∀ i, 0 < p i ∧ p i < 1) (i j : I) :
    0<row f p i j ↔ j=i ∨ j=f i ∨ j=f (f i) := by
  have a:=rates i; have b:=rates (f i); have h : 0<2-p i-p (f i) := by linarith
  have u : 0<1-p i := by linarith
  have v:=mul_pos a.1 h; have t:=mul_pos a.1 b.1; have k:=sq_pos_of_pos u
  have core (x y z : Prop) [Decidable x] [Decidable y] [Decidable z]
      (A B C : ℝ) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) :
      (0 < (if x then A else 0)+(if y then B else 0)+(if z then C else 0)) ↔ x ∨ y ∨ z := by
    by_cases X : x <;> by_cases Y : y <;> by_cases Z : z <;> simp [X,Y,Z] <;> linarith
  exact core _ _ _ _ _ _ k v t

private theorem alternatives {I : Type*} [DecidableEq I] (f g : Equiv.Perm I) (p q : I → ℝ)
    (pf : ∀ i, 0 < p i ∧ p i < 1) (qg : ∀ i, 0 < q i ∧ q i < 1)
    (gl : ∀ i, g (g i) ≠ i) (h : ∀ i j, row f p i j = row g q i j) (i : I) :
    (g i=f i ∧ g (g i)=f (f i)) ∨ (g i=f (f i) ∧ g (g i)=f i) := by
  have cov j := (support g q qg i j).symm.trans ((h i j) ▸ support f p pf i j)
  have a:=(cov (g i)).mp (Or.inr (Or.inl rfl)); have b:=(cov (g (g i))).mp (Or.inr (Or.inr rfl))
  have n:=neq g gl i; grind

/-- **Only entire three-cycles with rate sum two can be reversed without changing the rows.**
Compare two permutations on the same named states, neither with one- or
two-cycles. Each state in each model has a strictly interior advance rate.
Their two-tick rows agree exactly when all rates coincide and each state
either keeps both its first two successors, or lies on a three-cycle with
rate sum two whose two successors are exchanged. In the latter case both
other states on that triangle reverse as well. No overall transitivity or
finiteness is required.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies permutation letters as deterministic updates. The triangle exception is local. Proved
here. -/
theorem identify {I : Type*} [DecidableEq I] (f g : Equiv.Perm I) (p q : I → ℝ)
    (pf : ∀ i, 0 < p i ∧ p i < 1) (qg : ∀ i, 0 < q i ∧ q i < 1)
    (fl : ∀ i, f (f i) ≠ i) (gl : ∀ i, g (g i) ≠ i) :
    (∀ i j,row f p i j=row g q i j) ↔ p=q ∧ ∀ i,
      (g i=f i ∧ g (g i)=f (f i)) ∨ (f (f (f i))=i ∧ p i+p (f i)+p (f (f i))=2 ∧
        g i=f (f i) ∧ g (f (f i))=f i ∧ g (f i)=i) := by
  constructor
  · intro h; have eq : p=q := by
      funext i; have a:=h i i; have n:=neq f fl i; have m:=neq g gl i
      simp [row,Ne.symm n.1,Ne.symm m.1,Ne.symm (fl i),Ne.symm (gl i)] at a
      have u:=pf i; have v:=qg i; nlinarith [sq_nonneg (p i-q i)]
    subst q; refine ⟨rfl,?_⟩; intro i; let x:=f i; let y:=f x
    have alt:=alternatives f g p p pf qg gl h
    rcases alt i with a|⟨a,b⟩; · exact Or.inl a
    change g i=y at a; rw [a] at b; change g y=x at b
    have close : f y=i := by
      rcases alt y with k|k
      · have eq : f x=i := f.injective (b.symm.trans k.1).symm; exact (fl i eq).elim
      · exact f.injective (k.1.symm.trans b)
    have gx : g x=i := by
      rcases alt x with k|k
      · have e : g x=g i := k.1.trans a.symm; exact ((neq f fl i).1 (g.injective e)).elim
      · exact k.1.trans close
    have rr:=h i y; have yi : y≠i := fl i; have yx : y≠x := (neq f fl i).2
    change row f p i y=row g p i y at rr
    simp only [row,ite_eq_right yi,zero_add,a,b,ite_true,ite_eq_right yx,zero_add,add_zero] at rr
    have eqY : y=f (f i) := rfl
    have neX : y≠f i := yx
    simp only [ite_eq_left eqY,ite_eq_right neX,zero_add] at rr
    have v:=mul_left_cancel₀ (pf i).1.ne' rr
    exact Or.inr ⟨close,by linarith,a,b,gx⟩
  · rintro ⟨rfl,loc⟩ i j; rcases loc i with ⟨a,b⟩|⟨_,v,a,b,_⟩
    · unfold row; rw [b,a]
    · have first : 2-p i-p (f i)=p (f (f i)) := by linarith
      have second : 2-p i-p (f (f i))=p (f i) := by linarith
      simp only [row,a,b,first,second]; ring

/-- **Every choice of eligible whole triangles gives a fitting permutation letter.**
Let a permutation have no one- or two-cycles and all its state rates be
strictly between zero and one. A selected predicate is constant under the
permutation, and each selected state returns after three steps with the
three rates summing to two. There is a permutation advancing twice on every
selected state and once elsewhere. Its two-tick law is the original one
with the rates unchanged. This includes selecting no triangle or several
disjoint triangles simultaneously.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The simultaneous reversal is local. Proved here. -/
theorem switches {I : Type*} [DecidableEq I] (f : Equiv.Perm I) (p : I → ℝ)
    (pf : ∀ i, 0 < p i ∧ p i < 1) (fl : ∀ i, f (f i) ≠ i) (K : I → Prop) [DecidablePred K]
    (stable : ∀ i, K (f i) ↔ K i)
    (good : ∀ i, K i → f (f (f i)) = i ∧ p i + p (f i) + p (f (f i)) = 2) :
    ∃ g : Equiv.Perm I, (∀ i,g i=if K i then f (f i) else f i) ∧ ∀ i j,row g p i j=row f p i j := by
  let go:=fun i => if K i then f (f i) else f i
  let back:=fun i => if K i then f i else f.symm i
  have sk i : K (f.symm i) ↔ K i := by simpa using (stable (f.symm i)).symm
  let g : Equiv.Perm I := ⟨go,back,by intro i; by_cases h : K i <;> simp [go,back,stable,h,good],
    by intro i; by_cases h : K i <;> simp [go,back,sk,stable,h,good]⟩
  have val i : g i=go i := rfl
  have gl i : g (g i)≠i := by
    by_cases h : K i
    · simp only [val,go,ite_eq_left h,stable]; rw [(good i h).1]; exact (neq f fl i).1
    · simpa [val,go,stable,h] using fl i
  refine ⟨g,fun _ => rfl,fun i j => ?_⟩; symm; apply ((identify f g p p pf pf fl gl).mpr ?_) i j
  refine ⟨rfl,fun i => ?_⟩; by_cases h : K i
  · right; have c:=(good i h).1; simp [val,go,stable,h,c,(good i h).2]
  · left; simp [val,go,stable,h]

end LazyTick

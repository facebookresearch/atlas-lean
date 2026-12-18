/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Atomic factorizations in Dirichlet's monoid of integers congruent to one modulo four

## References

* F. Lemmermeyer, [*Quadratic number fields*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
  Fall 2003, §6, p. 9.
-/

namespace MetaMathlibExt

/-- **Dirichlet's multiplicative monoid modulo four.**
This is the monoid of natural numbers congruent to one modulo four; all its elements are positive.

Source: F. Lemmermeyer, [*Quadratic number fields*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
§6, p. 9. -/
@[expose] public def dirichletFourMonoid : Submonoid ℕ where
  carrier := {n | n%4=1}
  one_mem' := rfl
  mul_mem' := by intro x y hx hy; change x*y%4=1; rw [Nat.mul_mod,hx,hy]

private abbrev M := dirichletFourMonoid
private lemma unit {a : M} : IsUnit a ↔ a.val=1 := by
  refine ⟨fun h ↦ Nat.isUnit_iff.mp (h.map M.subtype),fun h ↦ ?_⟩
  exact (show a=1 from Subtype.ext h) ▸ isUnit_one
private def entry (p q : ℕ) (hp : p % 4 = 3) (hq : q % 4 = 3) : M :=
  ⟨p*q,by change p*q%4=1; rw [Nat.mul_mod,hp,hq]⟩
private lemma atom {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (rp : p % 4 = 3) (rq : q % 4 = 3) :
    Irreducible (entry p q rp rq) := by
  have hpos := hp.one_lt; have hpos' := hq.one_lt
  refine ⟨fun hh ↦ ?_,?_⟩
  · have h := unit.mp hh; change p*q=1 at h; simp_all
  · intro x y he; have H : p*q=x.val*y.val := congrArg Subtype.val he
    obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp (show x.val ∣ p*q from ⟨_,H⟩)
    have hx := x.property; change x.val%4=1 at hx
    rcases (Nat.dvd_prime hp).mp ha with rfl|rfl <;> rcases (Nat.dvd_prime hq).mp hb with rfl|rfl
    · exact Or.inl (unit.mpr (by simpa using hab.symm))
    · simp [← hab,rq] at hx
    · simp [← hab,rp] at hx
    · right; apply unit.mpr; rw [hab] at H
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < x.val) (by simpa using H.symm)

private lemma cancel {x a b : M} (h : x * a = x * b) : a = b := by
  apply Subtype.ext; have hx : x.val%4=1 := x.property
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < x.val) (congrArg Subtype.val h)

private lemma singleton_of_atom (l : List M) (a : M) (ha : Irreducible a)
    (hl : l.prod = a) (h : ∀ x ∈ l, Irreducible x) : l=[a] := by
  cases l with
  | nil => exact False.elim (ha.not_isUnit (hl ▸ isUnit_one))
  | cons x xs =>
    cases xs with
    | nil => simpa using hl
    | cons y ys =>
      have H := ha.isUnit_or_isUnit hl.symm
      exact False.elim <| H.elim (h x (by simp)).not_isUnit
        (fun hh ↦ (h y (by simp)).not_isUnit ((IsUnit.mul_iff.mp hh).1))

/-- **Exactly two irreducible factorizations in Dirichlet's example.**
Let $p,q$ be distinct primes congruent to three modulo four. In the monoid of positive
integers congruent to one modulo four, the irreducible factorizations of $p^2q^2$, ignoring
order, are exactly $(p^2)(q^2)$ and $(pq)(pq)$. For $p=3,q=7$ these are $441=9\cdot49=21^2$.

Source: F. Lemmermeyer, [*Quadratic number fields*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
§6, p. 9. Exhaustiveness and the two-prime generalization are derived here. -/
public theorem dirichlet_441_exact_factorizations {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (rp : p % 4 = 3) (rq : q % 4 = 3) (hne : p ≠ q) :
    ∃ A B C : dirichletFourMonoid, A.val=p^2 ∧ B.val=q^2 ∧ C.val=p*q ∧
      ¬ [A,B].Perm [C,C] ∧ ∀ l : List dirichletFourMonoid,
        (l.prod=A*B ∧ ∀ x ∈ l, Irreducible x) ↔ l.Perm [A,B] ∨ l.Perm [C,C] := by
  let A := entry p p rp rp; let B := entry q q rq rq; let C := entry p q rp rq
  have hA := atom hp hp rp rp; have hB := atom hq hq rq rq; have hC := atom hp hq rp rq
  have hmul : A*B=C*C := Subtype.ext (by change (p*p)*(q*q)=(p*q)*(p*q); ring)
  refine ⟨A,B,C,by simp [A,entry,sq],by simp [B,entry,sq],rfl,?_,?_⟩
  · intro h; have hh := h.mem_iff.mp (show A ∈ [A,B] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hh
    exact hne (Nat.eq_of_mul_eq_mul_left hp.pos (congrArg Subtype.val hh))
  intro l; constructor
  · rintro ⟨hl,hi⟩; cases l with
    | nil => change 1=A*B at hl
             exact False.elim (hA.not_isUnit ((IsUnit.mul_iff.mp (hl ▸ isUnit_one)).1))
    | cons x xs =>
      have H : x.val*xs.prod.val=p^2*q^2 := by
        rw [sq,sq]; exact congrArg Subtype.val hl
      obtain ⟨d,e,hd,he,hde⟩ := Nat.dvd_mul.mp (show x.val ∣ p^2*q^2 from ⟨_,H.symm⟩)
      obtain ⟨i,hi₂,ri⟩ := (Nat.dvd_prime_pow hp).mp hd
      obtain ⟨j,hj₂,rj⟩ := (Nat.dvd_prime_pow hq).mp he
      have hx := hi x (by simp); have hxmod := x.property; change x.val%4=1 at hxmod
      have opt : x=A ∨ x=B ∨ x=C := by
        rw [← hde,ri,rj,Nat.mul_mod,Nat.pow_mod,Nat.pow_mod q,rp,rq] at hxmod
        rw [ri,rj] at hde
        interval_cases i <;> interval_cases j <;> norm_num at hxmod <;> norm_num at hde
        · exact False.elim (hx.not_isUnit (unit.mpr hde.symm))
        · exact Or.inr (Or.inl (Subtype.ext (by change x.val=q*q; simpa only [sq] using hde.symm)))
        · exact Or.inr (Or.inr (Subtype.ext hde.symm))
        · exact Or.inl (Subtype.ext (by change x.val=p*p; simpa only [sq] using hde.symm))
        · have heq : x=A*B := Subtype.ext (by
            change x.val=(p*p)*(q*q); simpa only [sq] using hde.symm)
          exact False.elim ((hx.isUnit_or_isUnit heq).elim hA.not_isUnit hB.not_isUnit)
      have htail : ∀ z ∈ xs, Irreducible z := fun z hz ↦ hi z (List.mem_cons_of_mem _ hz)
      change x*xs.prod=A*B at hl
      rcases opt with rfl|rfl|rfl
      · obtain rfl := singleton_of_atom xs B hB (cancel hl) htail
        exact Or.inl (List.Perm.refl _)
      · rw [mul_comm A B] at hl
        obtain rfl := singleton_of_atom xs A hA (cancel hl) htail
        exact Or.inl (List.Perm.swap ..)
      · rw [hmul] at hl; obtain rfl := singleton_of_atom xs C hC (cancel hl) htail
        exact Or.inr (List.Perm.refl _)
  · rintro (h|h)
    · refine ⟨by simpa using h.prod_eq,?_⟩; intro x hx
      rcases List.mem_cons.mp (h.mem_iff.mp hx) with rfl|hb
      · exact hA
      · exact List.mem_singleton.mp hb ▸ hB
    · refine ⟨by simpa [hmul] using h.prod_eq,?_⟩; intro x hx
      have hh := h.mem_iff.mp hx; simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hh
      exact hh ▸ hC

end MetaMathlibExt

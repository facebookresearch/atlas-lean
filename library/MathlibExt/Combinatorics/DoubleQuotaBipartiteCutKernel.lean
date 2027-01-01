/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Null directions of double-quota bipartite cut contrasts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cuts, pp. 31–32. Vadhan compares random cut scores. These contrasts are observed only on
prescribed slices in two vertex banks, not under independent fair signs.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DoubleQuotaBipartiteCutKernel
open Finset

private def test {I : Type*} [Fintype I] (S : Finset I) (f : I → ℤ) :=
  2*(∑ i∈S,f i)-∑ i,f i

/-- **Signed cut contrast with independent prescribed choices on the two shores.**
Vertices in each chosen set receive sign $+1$, all others sign $-1$. The sum
of edge weights times the product of the endpoint signs is uncut weight minus
cut weight. Quotas below restrict only the cardinalities, not the named sets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cuts, pp. 31–32. Vadhan studies the score of a cut. This signed two-quota bipartite
observation is defined here. -/
def contrast {I J : Type*} [Fintype I] [Fintype J] (w : I → J → ℤ) (S : Finset I) (T : Finset J) :=
  2*(∑ i∈S,(2*(∑ j∈T,w i j)-∑ j,w i j)) - ∑ i,(2*(∑ j∈T,w i j)-∑ j,w i j)

private theorem constant {I : Type*} [Fintype I] (S : Finset I) (c : ℤ) :
    test S (fun _ ↦ c)=(2*S.card-(Fintype.card I:ℤ))*c := by simp [test]; ring

private theorem kernel {I : Type*} [Fintype I] (A : Finset I) (a b : I)
    (ha : a ∈ A) (hb : b ∉ A) (f : I → ℤ) (obs : ∀ S : Finset I,S.card=A.card → test S f=0) :
    (∀ i,f i=f a) ∧ (2*A.card-(Fintype.card I:ℤ))*f a=0 := by
  classical
  have cross i j (h : i∈A) (k : j∉A) : f i=f j := by
    let E := A.erase i; have ni : i∉E := by simp [E]
    have nj : j∉E := fun v ↦ k (mem_of_mem_erase v)
    have e : insert i E=A := insert_erase h
    have eq : (insert j E).card=A.card := by
      rw [←e,card_insert_of_notMem nj,card_insert_of_notMem ni]
    have v := obs (insert j E) eq; have u := obs (insert i E) (by rw [e]); dsimp only [test] at u v
    simp only [sum_insert ni,sum_insert nj] at u v; omega
  have all i : f i=f a := by
    by_cases h : i∈A
    · exact (cross i b h hb).trans (cross a b ha hb).symm
    · exact (cross a i ha h).symm
  have e := obs A rfl; have eq : f=(fun _ ↦ f a) := funext all; conv at e => lhs; rw [eq,constant]
  exact ⟨all,e⟩

/-- **The two quota imbalances decide exactly which additive margins are hidden.**
On finite shores, require each quota to be strictly between zero and the size of
that shore, and test every pair of subsets of those sizes. An invisible table is its
base row plus a row-dependent offset relative to that row. All such offsets vanish
when the opposite (column) quota is unbalanced. If the row quota is unbalanced the
base row must be constant. When both are unbalanced even that constant vanishes.
With two balanced quotas the base row and row offsets are otherwise arbitrary. Apply
to a difference of weight tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cuts, pp. 31–32. Vadhan discusses unconstrained random cuts. These four null spaces
concern signed observations with fixed quotas on both shores. -/
theorem invisible {I J : Type*} [Fintype I] [Fintype J]
    (A : Finset I) (B : Finset J) (a a' : I) (b b' : J) (ha : a ∈ A) (ha' : a' ∉ A)
    (hb : b ∈ B) (hb' : b' ∉ B) (w : I → J → ℤ) :
    let m := 2*A.card-(Fintype.card I:ℤ); let n := 2*B.card-(Fintype.card J:ℤ)
    (∀ S : Finset I,S.card=A.card → ∀ T : Finset J,T.card=B.card → contrast w S T=0) ↔
      (∀ i j,w i j=w a j+(w i b-w a b)) ∧ (∀ i,n*(w i b-w a b)=0) ∧
        (m≠0 → (∀ j,w a j=w a b) ∧ n*w a b=0) := by
  classical
  intro m n; constructor
  · intro obs; have outer T (sz : T.card=B.card) := kernel A a a' ha ha'
      (fun i ↦ test T (w i)) (fun S h ↦ obs S h T sz)
    have inner i := kernel B b b' hb hb' (fun j ↦ w i j-w a j) (by
      intro T sz; have e := (outer T sz).1 i; dsimp only [test] at e ⊢
      rw [sum_sub_distrib,sum_sub_distrib]; linarith only [e])
    refine ⟨fun i j ↦ by linarith only [(inner i).1 j],fun i ↦ (inner i).2,?_⟩
    intro nz; apply kernel B b b' hb hb'; intro T sz
    exact (mul_eq_zero.mp (outer T sz).2).resolve_left nz
  · rintro ⟨form,col,row⟩ S sz T tz
    have inner i : test T (w i)=test T (w a) := by
      have e : w i=(fun j ↦ w a j+(w i b-w a b)) := funext (form i)
      rw [e]; dsimp only [test]; simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,tz]
      have z := col i; dsimp only [n] at z; linear_combination z
    change test S (fun i ↦ test T (w i))=0; simp_rw [inner]; rw [constant,sz]; change m*_=0
    by_cases z : m=0
    · rw [z,zero_mul]
    · obtain ⟨same,v⟩ := row z; have e : w a=(fun _ ↦ w a b) := funext same
      rw [e,constant,tz]; change m*(n*w a b)=0; rw [v,mul_zero]

end MathlibExt.Combinatorics.DoubleQuotaBipartiteCutKernel

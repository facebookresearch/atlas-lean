/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Calibration from the two extreme leaves of a biased binary parse -/

@[expose] public section
namespace ExtremeBias

private theorem complement (p : ℚ) : (1-p).den=p.den := by
  simp

private theorem denom {p : ℚ} (pos : 0 < p) (small : p < 1) : 1<p.den := by
  by_contra! low; have h : p.den=1 := by have t:=p.den_pos; omega
  have e:=(Rat.den_eq_one_iff p).mp h
  have n : (1:ℤ)≤p.num := by have v:=Rat.num_pos.mpr pos; omega
  have k : (1:ℚ)≤p.num := by exact_mod_cast n
  linarith

private theorem order {p q : ℚ} (h : p < q) (pp : 0 < p) (ql : q < 1) {d e : ℕ} (dp : 0 < d)
    (same : p ^ d = q ^ e) : d<e := by
  by_contra! ed
  have low : p^d<q^d := pow_lt_pow_left₀ h pp.le dp.ne'
  exact low.not_ge (same ▸ (pow_right_strictAnti₀ (pp.trans h) ql).antitone ed)

/-- **Two extreme masses identify the rational bias and both unknown extreme depths.**
Two models have rational left-turn probabilities strictly between zero and
one. Their respective all-left and all-right path lengths are positive
integers. The all-left masses are equal and the all-right masses are equal.
Then the left-turn probabilities agree, and so do the two left depths and
the two right depths. No common denominator, whole-tree leaf count, or
upper bound on the depths is given.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies full binary paths. The extreme-mass calibration is local. Proved here. -/
theorem extremes (p q : ℚ) (pp : 0 < p) (pl : p < 1) (qp : 0 < q) (ql : q < 1)
    (d e r s : ℕ) (dp : 0 < d) (ep : 0 < e) (rp : 0 < r) (sp : 0 < s)
    (left : p ^ d = q ^ e) (right : (1 - p) ^ r = (1 - q) ^ s) : p=q ∧ d=e ∧ r=s := by
  have a:=congrArg Rat.den left; have b:=congrArg Rat.den right
  simp only [Rat.den_pow,complement] at a b
  have contra {P Q : ℕ} (hp : 1<P) (hq : 1<Q) {D E R S : ℕ} (de : D<E) (sr : S<R)
      (l : P^D=Q^E) (r : P^R=Q^S) : False := by
    rcases le_total P Q with pq|qp'
    · exact (Nat.pow_lt_pow_right hq de).not_ge (l ▸ Nat.pow_le_pow_left pq D)
    · exact (Nat.pow_lt_pow_right hp sr).not_ge (r ▸ Nat.pow_le_pow_left qp' S)
  have eq : p=q := by
    rcases lt_trichotomy p q with lt|eq|gt
    · exact (contra (denom pp pl) (denom qp ql) (order lt pp ql dp left)
        (order (by linarith : 1-q<1-p) (by linarith) (by linarith) sp right.symm) a b).elim
    · exact eq
    · exact (contra (denom qp ql) (denom pp pl) (order gt qp pl ep left.symm)
        (order (by linarith : 1-p<1-q) (by linarith) (by linarith) rp right) a.symm b.symm).elim
  subst q; exact ⟨rfl,pow_right_injective₀ pp pl.ne left,
    pow_right_injective₀ (by linarith : 0<1-p) (by linarith) right⟩

/-- **A parse shape has one leaf or two ordered children.**
The left and right child are distinguished. Every internal vertex has both
children and no leaf is omitted from the left-to-right list of outcomes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies full ordered parse trees. This shape type is local. Defined here. -/
inductive Shape where
  | leaf
  | fork (l r : Shape)
  deriving DecidableEq

/-- **Each ordered leaf receives the mass of its directed root path.**
The incoming mass is z. A fork sends p times its incoming mass left and one
minus p times it right. The leaf outcomes are listed from left to right.
The register makes sense over a commutative ring, even for weights that are
not probabilities.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary forks. The common-bias leaf register is local. Defined here. -/
def law {K : Type*} [CommRing K] (p : K) : Shape → K → List K
  | .leaf,z => [z]
  | .fork l r,z => law p l (z*p)++law p r (z*(1-p))

private def depth (left : Bool) : Shape → ℕ
  | .leaf => 0
  | .fork l r => (if left then depth left l else depth left r)+1

private theorem ends {K : Type*} [CommRing K] (p z : K) (t : Shape) :
    (law p t z).head?=some (z*p^(depth true t)) ∧
      (law p t z).getLast?=some (z*(1-p)^(depth false t)) := by
  induction t generalizing z with
  | leaf => simp [law,depth]
  | fork l r ih jh =>
    obtain ⟨hl,_⟩:=ih (z*p); obtain ⟨_,hr⟩:=jh (z*(1-p))
    simp only [law,List.head?_append,hl,Option.some_or,List.getLast?_append,hr,depth,ite_true,
      Bool.false_eq_true,ite_false,pow_succ]; constructor <;> congr 1 <;> ring

/-- **Agreement on the extreme leaves of two nontrivial ordered parses fixes the rational bias.**
The root mass is one in each tree. Both shapes are binary forks and the two
rational biases are strictly interior. If the first masses agree and the
last masses agree, the two biases coincide, even if the two trees have
different numbers of leaves or other leaf probabilities.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parse leaves. The two-outcome observation is local. Proved here. -/
theorem calibrated (p q : ℚ) (pp : 0 < p) (pl : p < 1) (qp : 0 < q) (ql : q < 1)
    (l r u v : Shape) (left : (law p (.fork l r) 1).head? = (law q (.fork u v) 1).head?)
    (right : (law p (.fork l r) 1).getLast? = (law q (.fork u v) 1).getLast?) : p=q := by
  rw [(ends p 1 _).1,(ends q 1 _).1] at left; rw [(ends p 1 _).2,(ends q 1 _).2] at right
  simp only [one_mul,Option.some.injEq] at left right
  exact (extremes p q pp pl qp ql _ _ _ _ (by simp [depth]) (by simp [depth])
    (by simp [depth]) (by simp [depth]) left right).1

/-- **The two three-leaf associations can have the same ordered law at distinct real biases.**
Let p be the positive root of p squared plus p equals one, and q its
complement. Both lie strictly between zero and one and differ. The ordered
left-associated three-leaf fork at p and the right-associated one at q have
identical full leaf lists, not only the same two extreme leaves.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered associations. The boundary example is local. Proved here. -/
theorem realAlias : ∃ p q : ℝ, 0<p ∧ p<1 ∧ 0<q ∧ q<1 ∧ p≠q ∧ q=1-p ∧ p^2+p=1 ∧
    law p (.fork (.fork .leaf .leaf) .leaf) 1=law q (.fork .leaf (.fork .leaf .leaf)) 1 := by
  let p:=(Real.sqrt 5-1)/2; let q:=1-p
  have sq:=Real.sq_sqrt (by norm_num : (0:ℝ)≤5); have nn:=Real.sqrt_nonneg 5
  have lo : 2<Real.sqrt 5 := by nlinarith
  have hi : Real.sqrt 5<3 := by nlinarith
  have key : p^2+p=1 := by dsimp [p]; nlinarith
  refine ⟨p,q,by dsimp [p]; linarith,by dsimp [p]; linarith,by dsimp [q,p]; linarith,
    by dsimp [q,p]; linarith,by dsimp [q,p]; linarith,rfl,key,?_⟩
  simp [law,q]; constructor <;> nlinarith

end ExtremeBias

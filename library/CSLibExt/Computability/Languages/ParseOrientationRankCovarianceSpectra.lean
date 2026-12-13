/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Joint rank fluctuations of independently reversed forks -/

@[expose] public section
namespace ForkSpectrum
open Finset

/-- **A fork reversal moves each named leaf by the size of its opposite child.**
In a finite ordered parse, let L and R be the disjoint sets of leaves in the
left and right children. Reversing the two blocks shifts every left child leaf
right by the number of right leaves and every right child leaf left by the
number of left leaves. Other leaves do not move. Positions count from zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parse forks. The rank displacement vector is local. Defined here. -/
def contrast {I : Type*} [DecidableEq I] (L R : Finset I) (i : I) : ℝ :=
  (if i ∈ L then (R.card:ℝ) else 0) - (if i ∈ R then (L.card:ℝ) else 0)

/-- **Expose independent fork coins and read a score on the final vector of leaf ranks.**
Start from the named reference ranks. Expose the finite roster of forks in
order. With its individual bias add the entire displacement vector of the
current fork, otherwise leave the ranks alone. On termination evaluate the
given real score. With biases in the closed unit interval this is its finite
expectation, including deterministic flips at either endpoint.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
full binary shapes. The joint rank-score experiment is local. Defined here. -/
noncomputable def sample {I J : Type*} (p : J → ℝ) (v : J → I → ℝ) :
    List J → (I → ℝ) → ((I → ℝ) → ℝ) → ℝ
  | [],x,f => f x
  | j::l,x,f => (1-p j)*sample p v l x f+p j*sample p v l (fun i => x i+v j i) f

/-- **Subtract the product of the mean ranks from the mean of their product.**
For the stated finite roster of independent flips, start both named rank
readings at the same reference vector and take their joint covariance.
The same fork coin is used for both coordinates, not two independent copies.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named leaves. This centered two-leaf observation is local. Defined here. -/
noncomputable def cov {I J : Type*} (p : J → ℝ) (v : J → I → ℝ) (l : List J)
    (x : I → ℝ) (a b : I) := sample p v l x (fun y => y a*y b)-
    sample p v l x (fun y => y a)*sample p v l x (fun y => y b)

private theorem raw {I J : Type*} (p : J → ℝ) (v : J → I → ℝ) (l : List J) (a b : I) :
    let shift:=fun i => (l.map (fun j => p j*v j i)).sum
    let energy:=(l.map (fun j => p j*(1-p j)*v j a*v j b)).sum
    (∀ x, sample p v l x (fun y => y a)=x a+shift a) ∧
    (∀ x, sample p v l x (fun y => y b)=x b+shift b) ∧
    ∀ x, sample p v l x (fun y => y a*y b)=(x a+shift a)*(x b+shift b)+energy := by
  induction l with
  | nil => simp [sample]
  | cons j l ih =>
    obtain ⟨u,w,z⟩:=ih; dsimp only; simp only [sample,List.map_cons,List.sum_cons,u,w,z]
    constructor; · intro x; ring
    constructor <;> intro x <;> ring

private theorem tensor {I J : Type*} [Fintype J] (p : J → ℝ) (v : J → I → ℝ) (l : List J)
    (roster : l.Perm (univ : Finset J).toList) (x : I → ℝ) (a b : I) :
    cov p v l x a b=∑ j,p j*(1-p j)*v j a*v j b := by
  obtain ⟨u,w,z⟩:=raw p v l a b; rw [cov,z,u,w]; ring_nf
  have eq (f : J → ℝ) : (l.map f).sum=∑ j,f j := by rw [(roster.map f).sum_eq]; simp
  exact eq _

private theorem dot {I : Type*} [Fintype I] [DecidableEq I] (L R : Finset I) (f : I → ℝ) :
    (∑ i,contrast L R i*f i)=R.card*(∑ i ∈ L,f i)-L.card*(∑ i ∈ R,f i) := by
  simp only [contrast,sub_mul,sum_sub_distrib]; congr 1 <;>
    simp [ite_mul,←mul_sum]

private theorem orth {I : Type*} [Fintype I] [DecidableEq I] (L R A B : Finset I) (v : ℝ)
    (flat : ∀ i ∈ A ∪ B, contrast L R i = v) : (∑ i,contrast L R i*contrast A B i)=0 := by
  have t i : contrast L R i*contrast A B i=contrast A B i*v := by
    by_cases h : i ∈ A∪B
    · rw [flat i h,mul_comm]
    · simp only [mem_union,not_or] at h; simp [contrast,h.1,h.2]
  simp_rw [t]; rw [dot]; simp; ring

private theorem norm {I : Type*} [Fintype I] [DecidableEq I] (L R : Finset I)
    (dis : Disjoint L R) : (∑ i,contrast L R i*contrast L R i)=L.card*R.card*(L.card+R.card:ℝ) := by
  rw [dot]; have a i (m : i ∈ L) : contrast L R i=R.card := by
    simp [contrast,m,fun k => disjoint_left.mp dis m k]
  have b i (m : i ∈ R) : contrast L R i= -(L.card:ℝ) := by
    have no : i ∉ L := fun k => disjoint_left.mp dis k m
    simp [contrast,m,no]
  rw [sum_congr rfl a,sum_congr rfl b]; simp; ring

/-- **Each fork contrast is an exact rank-covariance eigenvector with a calibrated eigenvalue.**
The named forks split finite leaf populations into two disjoint children;
the matrix identity also allows an empty child with zero contrast.
For each pair of different forks the two supports are
disjoint or one whole fork lies in one child of the other. Read each fork
exactly once, independently, from any reference ranks. With bias p at a fork
whose children have l and r leaves, its nonzero signed contrast is an eigenvector
with eigenvalue p times (1 minus p) times l times r times (l plus r). The
whole covariance matrix is the sum of the corresponding contrast outer
products weighted by the flip variances, not merely a list of eigenvalues.
The identities hold algebraically for real inputs; probability biases lie
between zero and one.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
ordered binary parses. The joint rank spectrum is local. Proved here. -/
theorem spectrum {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (L R : J → Finset I) (dis : ∀ j, Disjoint (L j) (R j))
    (lam : ∀ j k, j ≠ k → Disjoint (L j ∪ R j) (L k ∪ R k) ∨
      L j ∪ R j ⊆ L k ∨ L j ∪ R j ⊆ R k ∨ L k ∪ R k ⊆ L j ∨ L k ∪ R k ⊆ R j)
    (p : J → ℝ) (l : List J) (roster : l.Perm (univ : Finset J).toList)
    (x : I → ℝ) :
    let v:=fun j => contrast (L j) (R j)
    let K:=cov p v l x
    (∀ a b,K a b=∑ j,p j*(1-p j)*v j a*v j b) ∧
    ∀ j a, (∑ i,K a i*v j i)=
      p j*(1-p j)*((L j).card*(R j).card*((L j).card+(R j).card:ℝ))*v j a := by
  classical
  intro v K; have mat:=tensor p v l roster x
  refine ⟨mat,?_⟩
  have constL j i (m : i ∈ L j) : v j i=(R j).card := by
    simp [v,contrast,m,fun k => disjoint_left.mp (dis j) m k]
  have constR j i (m : i ∈ R j) : v j i= -((L j).card:ℝ) := by
    have no : i ∉ L j := fun k => disjoint_left.mp (dis j) k m
    simp [v,contrast,m,no]
  have zero j k (ne : j≠k) : (∑ i,v j i*v k i)=0 := by
    have sym : (∑ i,v j i*v k i)=∑ i,v k i*v j i := by simp only [mul_comm]
    rcases lam j k ne with d|left|right|left|right
    · apply orth _ _ _ _ 0; intro i m; have off:=disjoint_left.mp d.symm m
      simp only [mem_union,not_or] at off; simp [contrast,off.1,off.2]
    · rw [sym]; exact orth _ _ _ _ _ (fun i m => constL k i (left m))
    · rw [sym]; exact orth _ _ _ _ _ (fun i m => constR k i (right m))
    · exact orth _ _ _ _ _ (fun i m => constL j i (left m))
    · exact orth _ _ _ _ _ (fun i m => constR j i (right m))
  intro j a; change (∑ i,cov p v l x a i*v j i)=_
  simp_rw [mat,sum_mul]; rw [sum_comm]; simp_rw [mul_assoc,←mul_sum]
  rw [sum_eq_single j]; · rw [norm _ _ (dis j)]; ring
  · intro k _ ne; rw [zero k j ne]; ring
  · simp

/-- **A measured rank covariance determines every fork bias up to an independent complement.**
On a finite disjoint-child hierarchy where different fork supports are disjoint
or one lies wholly in a single child of the other,
fix one left-child anchor leaf at each fork and require every right child to
be nonempty. Use all forks exactly once, independently, from given reference
ranks. Apply the measured real matrix to each contrast and read its anchor
coordinate. Divide by the contrast's squared norm and its positive anchor
entry. A matrix fits exactly when these extracted numbers all lie between
zero and one quarter, inclusive, and the resulting weighted contrast outer
products sum to the matrix. Every physical fit has those flip variances. Two
fitting bias lists differ only by choosing, at each fork, its bias or its
complement; either choice preserves the whole covariance, not just the anchor
readings. Physical biases range from zero to one, including zero, one half, and one.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
ordered parse leaves. The covariance fit and ambiguity test are local. Proved here. -/
theorem fit {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (L R : J → Finset I) (dis : ∀ j, Disjoint (L j) (R j))
    (lam : ∀ j k, j ≠ k → Disjoint (L j ∪ R j) (L k ∪ R k) ∨
      L j ∪ R j ⊆ L k ∨ L j ∪ R j ⊆ R k ∨ L k ∪ R k ⊆ L j ∨ L k ∪ R k ⊆ R j)
    (anchor : J → I) (left : ∀ j, anchor j ∈ L j) (right : ∀ j, (R j).Nonempty)
    (l : List J) (roster : l.Perm (univ : Finset J).toList) (x : I → ℝ) (K : I → I → ℝ) :
    let v := fun j => contrast (L j) (R j)
    let n := fun j => (L j).card*(R j).card*((L j).card+(R j).card:ℝ)
    let z := fun j => (∑ i, K (anchor j) i*v j i)/(n j*(R j).card)
    ((∃ p : J → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ 1) ∧ cov p v l x=K) ↔
      (∀ j, 0 ≤ z j ∧ z j ≤ 1/4) ∧ ∀ a b,K a b=∑ j,z j*v j a*v j b) ∧
    ∀ p q : J → ℝ, cov p v l x=K →
      (cov q v l x=K ↔ ∀ j,q j=p j ∨ q j=1-p j) := by
  classical
  intro v n z
  have read (p : J → ℝ) (match' : cov p v l x=K) (j : J) : z j=p j*(1-p j) := by
    have spec:=(spectrum L R dis lam p l roster x).2 j (anchor j)
    change (∑ i,cov p v l x (anchor j) i*v j i)=p j*(1-p j)*n j*v j (anchor j) at spec
    rw [match'] at spec
    have off : anchor j ∉ R j := disjoint_left.mp (dis j) (left j)
    have entry : v j (anchor j)=(R j).card := by simp [v,contrast,left j,off]
    have a : (0:ℝ)<(L j).card := by exact_mod_cast card_pos.mpr ⟨_,left j⟩
    have b : (0:ℝ)<(R j).card := by exact_mod_cast card_pos.mpr (right j)
    rw [entry] at spec; apply (div_eq_iff (show n j*(R j).card≠0 by dsimp [n]; positivity)).mpr
    rw [spec]; ring
  constructor
  · constructor
    · rintro ⟨p,phys,mat⟩; refine ⟨?_,?_⟩
      · intro j; rw [read p mat j]; have h:=phys j
        exact ⟨mul_nonneg h.1 (by linarith [h.2]),by nlinarith [sq_nonneg (p j-1/2)]⟩
      · intro a b; simp_rw [read p mat]; rw [←mat]; exact tensor p v l roster x a b
    · rintro ⟨bounds,matrix⟩; let p:=fun j => (1-Real.sqrt (1-4*z j))/2
      have quadratic j : (Real.sqrt (1-4*z j))^2=1-4*z j :=
        Real.sq_sqrt (by linarith [(bounds j).2])
      have solved j : p j*(1-p j)=z j := by dsimp [p]; nlinarith [quadratic j]
      refine ⟨p,?_,?_⟩
      · intro j; dsimp [p]; have h:=quadratic j; have non:=Real.sqrt_nonneg (1-4*z j)
        constructor <;> nlinarith [(bounds j).1,sq_nonneg (Real.sqrt (1-4*z j)-1)]
      · funext a b; rw [tensor p v l roster x a b,matrix]; simp_rw [solved]
  · intro p q hp; constructor
    · intro hq j; have eq:=(read p hp j).symm.trans (read q hq j)
      have h : (q j-p j)*(q j-(1-p j))=0 := by nlinarith
      exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp
    · intro cond; rw [←hp]; funext a b; rw [tensor q v l roster x,tensor p v l roster x]
      apply sum_congr rfl; intro j _; rcases cond j with h|h <;> rw [h]; ring

/-- **An isolated positive fork eigenvalue identifies one unsigned leaf split.**
Use finite disjoint-child forks with disjoint or child-nested supports and a
roster containing every fork exactly once. The chosen fork has two nonempty
children. Its scaled flip variance is positive and different from every other
fork's scaled variance. Any nonzero real displacement vector having this
covariance eigenvalue is a nonzero multiple of its contrast. Consequently its
nonzero coordinates are exactly the leaves of that fork, and its positive and
negative shores give the two child sets up to exchange. A repeated eigenvalue
or a deterministic flip does not have this guarantee.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
binary parse shapes. The isolated-mode split test is local. Proved here. -/
theorem mode {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (L R : J → Finset I) (dis : ∀ j, Disjoint (L j) (R j))
    (lam : ∀ j k, j ≠ k → Disjoint (L j ∪ R j) (L k ∪ R k) ∨
      L j ∪ R j ⊆ L k ∨ L j ∪ R j ⊆ R k ∨ L k ∪ R k ⊆ L j ∨ L k ∪ R k ⊆ R j)
    (p : J → ℝ) (l : List J) (roster : l.Perm (univ : Finset J).toList) (x : I → ℝ)
    (j : J) (u : I → ℝ) (nonzero : ∃ i, u i ≠ 0) :
    let v:=fun k => contrast (L k) (R k)
    let K:=cov p v l x
    let val:=fun k => p k*(1-p k)*((L k).card*(R k).card*((L k).card+(R k).card:ℝ))
    0<val j → (∀ k,k≠j → val k≠val j) → (∀ i,(∑ a,K i a*u a)=val j*u i) →
      ∃ s : ℝ,s≠0 ∧ ∀ i,u i=s*v j i := by
  classical
  intro v K val pos unique eig
  obtain ⟨mat,cols⟩:=spectrum L R dis lam p l roster x
  change ∀ a b,K a b=∑ k,p k*(1-p k)*v k a*v k b at mat
  change ∀ k a,(∑ i,K a i*v k i)=val k*v k a at cols
  have sym a b : K a b=K b a := by rw [mat,mat]; apply sum_congr rfl; intro k _; ring
  let dotU:=fun k => ∑ a,v k a*u a
  have vanish k (ne : k≠j) : dotU k=0 := by
    have h : val j*dotU k=val k*dotU k := calc
      _ = ∑ a,v k a*(∑ i,K a i*u i) := by
        simp_rw [eig]; dsimp [dotU]; rw [mul_sum]; apply sum_congr rfl; intro a _; ring
      _ = ∑ i,(∑ a,K i a*v k a)*u i := by
        simp_rw [mul_sum,sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro a _; rw [sym a i]; ring
      _ = _ := by simp_rw [cols]; dsimp [dotU]; simp [mul_assoc,mul_sum]
    exact (mul_eq_zero.mp (show (val k-val j)*dotU k=0 by linarith)).resolve_left
      (sub_ne_zero.mpr (unique k ne))
  let s:=p j*(1-p j)*dotU j/val j
  have line i : u i=s*v j i := by
    have h:=eig i; simp_rw [mat,sum_mul] at h; rw [sum_comm] at h
    have term (k : J) : (∑ a,p k*(1-p k)*v k i*v k a*u a)=p k*(1-p k)*v k i*dotU k := by
      dsimp [dotU]; rw [mul_sum]; apply sum_congr rfl; intro a _; ring
    simp_rw [term] at h; rw [sum_eq_single j (fun k _ ne => by rw [vanish k ne,mul_zero])
      (fun off => False.elim (off (mem_univ _)))] at h
    dsimp [s]; field_simp [pos.ne']; linarith
  refine ⟨s,?_,line⟩; rintro eq; obtain ⟨i,no⟩:=nonzero; apply no; rw [line,eq,zero_mul]

end ForkSpectrum

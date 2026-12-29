/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace GrossDyadicCrossed
open Matrix
/-- The index type `Fin 4`, for the four entries of an integral endomorphism of a rank-two
lattice and for the four generators in `crossed`. -/
public abbrev I := Fin 4
/-- Integer vectors with four coordinates, indexed by `I`. -/
public abbrev V := I → ℤ
/-- Coordinates $(x,y)$ of the element $x+y\omega$ of an order $\mathbb Z[\omega]$. -/
public abbrev Pair := ℤ × ℤ
/-- The trace $T$ of $w$ in the three cases $k=0,1,2$: $1$, $0$ and $1$. -/
public def traceT : Fin 3 → ℤ := ![1,0,1]
/-- The norm $N$ of $w$ in the three cases $k=0,1,2$: $-1$, $1$ and $0$. -/
public def normN : Fin 3 → ℤ := ![-1,1,0]
/-- The trace $u=2^eT$ of $\omega=2^ew$. -/
public def u (k : Fin 3) (e : Fin 13) := (2:ℤ) ^ e.val * traceT k
/-- The norm $v=4^eN$ of $\omega=2^ew$. -/
public def v (k : Fin 3) (e : Fin 13) := (4:ℤ) ^ e.val * normN k
/-- Multiplication in $\mathbb Z[\omega]$ with $\omega^2=t\omega-n$, in the coordinates of
`Pair`. -/
public def times (t n : ℤ) (x y : Pair) : Pair :=
  (x.1*y.1-n*x.2*y.2,x.1*y.2+x.2*y.1+t*x.2*y.2)
/-- Conjugation $x+y\omega\mapsto x+y(t-\omega)$, in the coordinates of `Pair`. -/
public def conj (t : ℤ) (x : Pair) : Pair := (x.1 + t * x.2, -x.2)
/-- The four generators $1$, $\omega$, $\tau$ and $\omega\tau$ of $O+O\tau$, where $\tau$ is
conjugation and $\omega$ acts by multiplication, applied to `w`. -/
public def crossed (t n : ℤ) (i : I) (w : Pair) : Pair :=
  (![w,times t n (0,1) w,conj t w,times t n (0,1) (conj t w)]:I → Pair) i
/-- The four integer entries of a map on `Pair`, read off from the images of $1$ and
$\omega$: the first coordinates of $f(1)$ and $f(\omega)$, then their second coordinates. -/
public def entries (f : Pair
    → Pair) : V := ![(f (1, 0)).1, (f (0, 1)).1, (f (1, 0)).2, (f (0, 1)).2]
/-- The $4\times4$ integer matrix whose $j$-th column holds the entries of the $j$-th
generator of $O+O\tau$, for $O=\mathbb Z[2^ew]$ in case $k$. -/
public def A (k : Fin 3) (e : Fin 13) : Matrix I I ℤ := fun i j => entries (crossed (u k e)
    (v k e) j) i
/-- The four natural numbers $1,1,g,|u^2-4v|/g$, where $g=\gcd(2,u)$. -/
public def factors (k : Fin 3) (e : Fin 13) : I
    → ℕ := let t:=u k e; let n:=v k e; let g:=Int.gcd 2 t
  ![1,1,g,(t^2-4*n).natAbs/g]
/-- The shift $s$ used by `rightC` and `rightInv` for $e\ge1$: zero for $k=1$, $-4$ at
$(k,e)=(0,1)$, zero at $(k,e)=(2,1)$, and $2^{e-1}$ otherwise. -/
private def shift (k : Fin 3) (e : Fin 13) : ℤ :=
  match k.val, e.val with
  | 1, _ => 0
  | 0, 1 => -4
  | _, 1 => 0
  | _, e => 2 ^ (e - 1)

/-- **Left change of basis.** An integer matrix, given by closed forms in $2^e$ and $4^e$ with
separate entries at $e=0$ and, for $k=0,2$, at $e=1$. The main theorem shows that it is
unimodular, with inverse `leftInv`, and that `leftC k e * A k e * rightC k e = diag k e`. -/
public def leftC (k : Fin 3) (e : Fin 13) : Matrix I I ℤ :=
  match k.val, e.val with
  | 0, 0 => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, -1, 0; 1, -2, 3, -1]
  | 0, 1 => !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, -4, 0; 1, -1, 6, -1]
  | 0, e => !![1, 0, 0, 0; 0, 0, 1, 0; 1, 0, 2 ^ e, -1;
      2 ^ (e - 1), -1, 6 * 4 ^ (e - 1), -2 ^ (e - 1)]
  | 1, 0 => !![1, 0, 0, 0; 0, -1, 0, 0; 0, 1, 1, 0; 1, 0, 0, -1]
  | 1, e => !![1, 0, 0, 0; 0, 0, 1, 0; 1, 0, 0, -1; 0, 1, 4 ^ e, 0]
  | _, 0 => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 1, -2, 1, -1]
  | _, 1 => !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 1, -1, 2, -1]
  | _, e => !![1, 0, 0, 0; 0, 0, 1, 0; 1, 0, 2 ^ e, -1;
      2 ^ (e - 1), -1, 2 * 4 ^ (e - 1), -2 ^ (e - 1)]

/-- **Inverse of the left change of basis.** Closed forms in $2^e$ and $4^e$, with separate
entries at the same small exponents as `leftC`. -/
public def leftInv (k : Fin 3) (e : Fin 13) : Matrix I I ℤ :=
  match k.val, e.val with
  | 0, 0 => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, -1, 0; 1, 1, -3, -1]
  | 0, 1 => !![1, 0, 0, 0; 0, 4, 1, 0; 0, 1, 0, 0; 1, 2, -1, -1]
  | 0, e => !![1, 0, 0, 0; 0, 4 ^ e, 2 ^ (e - 1), -1; 0, 1, 0, 0; 1, 2 ^ e, -1, 0]
  | 1, 0 => !![1, 0, 0, 0; 0, -1, 0, 0; 0, 1, 1, 0; 1, 0, 0, -1]
  | 1, e => !![1, 0, 0, 0; 0, -4 ^ e, 0, 1; 0, 1, 0, 0; 1, 0, -1, 0]
  | _, 0 => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 1, -2, 1, -1]
  | _, 1 => !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 1, 2, -1, -1]
  | _, e => !![1, 0, 0, 0; 0, 0, 2 ^ (e - 1), -1; 0, 1, 0, 0; 1, 2 ^ e, -1, 0]

/-- **Right change of basis.** At $e=0$ one matrix for each $k$; for $e\ge1$ the unipotent
matrix with entries $s$ and $-s$ in its last column, where $s$ is the shift above. -/
public def rightC (k : Fin 3) (e : Fin 13) : Matrix I I ℤ :=
  match k.val, e.val with
  | 0, 0 => !![1, 0, -1, -2; 0, 1, -1, -1; 0, 0, 1, 2; 0, 0, 0, 1]
  | 1, 0 => !![1, 0, 0, -1; 0, 1, 1, 0; 0, 0, 0, 1; 0, 0, 1, 0]
  | _, 0 => !![1, -1, 0, 0; 0, 0, 1, -1; 0, 1, 0, 0; 0, 0, 0, 1]
  | _, _ => !![1, 0, -1, shift k e; 0, 1, 0, -1; 0, 0, 1, -shift k e; 0, 0, 0, 1]

/-- **Inverse of the right change of basis.** At $e=0$ one matrix for each $k$; for $e\ge1$ the
unipotent matrix with the shift $s$ in its third row. -/
public def rightInv (k : Fin 3) (e : Fin 13) : Matrix I I ℤ :=
  match k.val, e.val with
  | 0, 0 => !![1, 0, 1, 0; 0, 1, 1, -1; 0, 0, 1, -2; 0, 0, 0, 1]
  | 1, 0 => !![1, 0, 1, 0; 0, 1, 0, -1; 0, 0, 0, 1; 0, 0, 1, 0]
  | _, 0 => !![1, 0, 1, 0; 0, 0, 1, 0; 0, 1, 0, 1; 0, 0, 0, 1]
  | _, _ => !![1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, shift k e; 0, 0, 0, 1]
private def same (a b : Matrix I I ℤ) := (List.finRange 4).all fun i =>
  (List.finRange 4).all fun j => decide (a i j=b i j)
private lemma meq {a b : Matrix I I ℤ} (h : same a b = true) : a = b := by
  ext i j; simp only [same,List.all_eq_true,decide_eq_true_eq] at h
  exact h i (List.mem_finRange _) j (List.mem_finRange _)
/-- The diagonal matrix with the entries of `factors k e`. -/
public def diag (k : Fin 3) (e : Fin 13) : Matrix I I ℤ := diagonal fun j => (factors k e j:ℤ)
private lemma eqs (k : Fin 3) (e : Fin 13) :
    leftC k e*leftInv k e=1 ∧ leftInv k e*leftC k e=1 ∧ rightC k e*rightInv k e=1 ∧
    rightInv k e*rightC k e=1 ∧ leftC k e*A k e*rightC k e=diag k e := by
  refine ⟨meq ?_,meq ?_,meq ?_,meq ?_,meq ?_⟩
  · exact (by decide +kernel : ∀ k e,same (leftC k e*leftInv k e) (1)=true) k e
  · exact (by decide +kernel : ∀ k e,same (leftInv k e*leftC k e) (1)=true) k e
  · exact (by decide +kernel : ∀ k e,same (rightC k e*rightInv k e) (1)=true) k e
  · exact (by decide +kernel : ∀ k e,same (rightInv k e*rightC k e) (1)=true) k e
  · exact (by decide +kernel : ∀ k e,same (leftC k e*A k e*rightC k e) (diag k e)=true) k e
/-- The map from integer vectors to the product of the cyclic groups of orders `factors k e`:
apply `leftC k e` and reduce each coordinate modulo its factor. -/
public def classOf (k : Fin 3) (e : Fin 13) (x : V) (i : I) : ZMod (factors k e i) :=
  (((leftC k e).mulVec x i:ℤ):ZMod (factors k e i))
private lemma quotient (k : Fin 3) (e : Fin 13) : Function.Surjective (classOf k e) ∧
    ∀ x:V,classOf k e x=0 ↔ ∃ a:V,(A k e).mulVec a=x := by
  obtain ⟨l,li,r,_,g⟩:=eqs k e
  constructor
  · intro z; refine ⟨(leftInv k e).mulVec (fun i => (z i).cast),?_⟩
    ext i; simp only [classOf,Matrix.mulVec_mulVec,l,Matrix.one_mulVec]
    exact ZMod.intCast_zmod_cast ..
  · intro x; have cond : classOf k e x=0 ↔ ∀ i:I,(factors k e i:ℤ)∣(leftC k e).mulVec x i := by
      simp only [funext_iff,classOf,Pi.zero_apply,ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [cond]; constructor
    · intro h; choose y hy using h; refine ⟨(rightC k e).mulVec y,?_⟩
      have eq : (leftC k e).mulVec x=(diag k e).mulVec y := by
        ext i; simpa [diag,Matrix.mulVec_diagonal] using hy i
      rw [←g,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec] at eq
      have inj : Function.Injective (leftC k e).mulVec := by
        intro a b h; have q:=congrArg (leftInv k e).mulVec h
        simpa only [Matrix.mulVec_mulVec,li,Matrix.one_mulVec] using q
      apply inj; simpa only [Matrix.mulVec_mulVec,Matrix.mul_assoc] using eq.symm
    · rintro ⟨a,rfl⟩ i; refine ⟨(rightInv k e).mulVec a i,?_⟩
      have h:=congrFun (congrArg (fun M:Matrix I I ℤ => M.mulVec ((rightInv k e).mulVec a)) g) i
      simpa only [Matrix.mulVec_mulVec,Matrix.mul_assoc,r,Matrix.mul_one,diag,
        Matrix.mulVec_diagonal] using h
end GrossDyadicCrossed
open GrossDyadicCrossed

/-- **Three crossed endomorphism lattices at dyadic conductors.**
Let $w^2-Tw+N=0$ with $(T,N)=(1,-1),(0,1),(1,0)$. For $0\le e\le12$ consider
$O=\mathbb Z[2^ew]$, conjugation $\tau$ and the sublattice $O+O\tau$ of the integral
endomorphisms of $O$. Put $u=2^eT$, $v=4^eN$ and $g=\gcd(2,u)$. Integral changes of basis
give the invariant factors $1,1,g,|u^2-4v|/g$. Thus the quotient is the product of the
cyclic groups of these orders. Its cardinality is $4^e|T^2-4N|$ in all 39 cases.

Source: B. H. Gross, “Heegner points and representation theory”, in *Heegner Points and Rankin
L-Series*, ed. H. Darmon and S.-W. Zhang, MSRI Publications 49, Cambridge University Press, 2004,
pp. 37–65, DOI 10.1017/CBO9780511756375.005. In the author's preprint, [§11, “Local test vectors”,
pp. 15–16](https://people.math.harvard.edu/~gross/preprints/heegner.pdf#page=16), Gross works over
the ring of integers $A$ of a local field, with the order $O=A+cO_E$, and notes that
$\operatorname{End}_A(O)$ contains the lattice $O+O\tau$. The computations for the 39 orders over
$\mathbb Z$, giving their invariant factors and the cardinality $4^e|T^2-4N|$, are derived here. -/
public theorem three_crossed_endomorphism_lattices_at_dyadic_conductors :
    (∀ (k:Fin 3) (e:Fin 13),leftC k e*leftInv k e=1 ∧ leftInv k e*leftC k e=1 ∧
      rightC k e*rightInv k e=1 ∧ rightInv k e*rightC k e=1 ∧ leftC k e*A k e*rightC k e=diag k e) ∧
    (∀ (k:Fin 3) (e:Fin 13),Function.Surjective (classOf k e) ∧
      ∀ x:V,classOf k e x=0 ↔ ∃ a:V,(A k e).mulVec a=x) ∧
    (∀ (k:Fin 3) (e:Fin 13),(∏ i:I,factors k e i)=4^e.val*((traceT k)^2-4*normN k).natAbs ∧
      factors k e 2∣factors k e 3) := ⟨eqs,quotient,by decide +kernel⟩
end MetaMathlibExt

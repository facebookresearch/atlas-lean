/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Executing a signed flow by token–hole exchanges on a circular word -/

@[expose] public section
namespace RingSlides
open Finset Function

/-- **An integer height names the occupied positions and records their cyclic token order.**
Reading the sites on the unrolled circular word, a mark raises the height by one and a hole
leaves it unchanged. On a tape with $n$ sites and $k$ tokens, one lap raises the register by
$k$ at every starting coordinate. Its additive constant is not required to be zero: the height
after a mark, modulo $k$, names that token relative to the chosen seam.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed word positions. The circular rank ledger is local. Defined here. -/
def tape (n k : ℕ) (A : ℤ → ℤ) := (∀ i, A i ≤ A (i + 1) ∧ A (i + 1) ≤ A i + 1) ∧
  ∀ i, A (i + n) = A i + k

/-- **A forward script moves a marked letter into its clockwise neighboring hole at each step.**
A boundary name is interpreted modulo the ring length. The site before that boundary must
be occupied and the following site empty in every lifted copy. Only the height at copies of
that boundary decreases by one; the old token's rank after the first site is its new rank
after the second. The physical order of the script is the list order. Reversing such a script
moves its tokens into adjacent holes in the opposite direction.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered positions. The exclusion-preserving script is local. Defined here. -/
inductive Down (n : ℕ) : (ℤ → ℤ) → List (Fin n) → (ℤ → ℤ) → Prop
  | nil (A) : Down n A [] A
  | slide {A B w} (a : Fin n)
      (ready : ∀ i : ℤ, i % n = a.val → A i = A (i - 1) + 1 ∧ A (i + 1) = A i)
      (later : Down n (fun i => if i % n = a.val then A i - 1 else A i) w B) : Down n A (a::w) B

private theorem residue {f : ℤ → ℤ} {n : ℕ} (p : Periodic f (n : ℤ)) (i : ℤ) : f (i % n) = f i := by
  have h:=p.int_mul (i / (n : ℤ)) (i % n)
  simpa only [Int.cast_id,Int.emod_add_ediv_mul] using h.symm

private def index (n : ℕ) (hn : 0 < n) (i : ℤ) : Fin n :=
  ⟨(i % n).toNat,by have a:=Int.emod_lt_of_pos i (by omega : (0:ℤ) < n); omega⟩

private theorem indexVal (n : ℕ) (hn : 0 < n) (i : ℤ) : (((index n hn i).val:ℕ):ℤ) = i % n := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (n : ℤ) ≠ 0))

private theorem corner {n k : ℕ} (pop : 0 < k ∧ k < n) (A B : ℤ → ℤ)
    (t : tape n k A) (s : tape n k B)
    (nz : ∃ i, B i < A i) : ∃ a : Fin n, B a.val < A a.val ∧ ∀ i : ℤ, i % n = a.val →
      A i = A (i - 1) + 1 ∧ A (i + 1) = A i := by
  classical
  let h:=fun i : ℤ => (n : ℤ) * A i - (k:ℤ) * i; let d:=fun i : ℤ => A i - B i
  have ph : Periodic h (n : ℤ) := by intro i; dsimp only [h]; rw [t.2]; ring
  have pd : Periodic d (n : ℤ) := by intro i; dsimp only [d]; rw [t.2,s.2]; ring
  have hn : 0 < n := by omega
  let E:=(univ : Finset (Fin n)).filter (fun i => 0 < d i.val)
  obtain ⟨i,pi⟩:=nz; have pos : 0 < d i := by dsimp [d]; omega
  have mem x (y : 0 < d x) : index n hn x ∈ E := by
    apply mem_filter.mpr; exact ⟨mem_univ _,by rw [indexVal,residue pd]; exact y⟩
  obtain ⟨a,ha,top⟩:=exists_max_image E (fun v => h v.val) ⟨_,mem i pos⟩
  have high x (px : 0 < d x) : h x ≤ h a.val := by
    have b:=top (index n hn x) (mem x px); rwa [indexVal,residue ph] at b
  have pa:=(mem_filter.mp ha).2; refine ⟨a,by dsimp only [d] at pa; omega,?_⟩; intro x atA
  have px : 0 < d x := by rw [←residue pd x,atA]; exact pa
  have hx : h x = h a.val := by rw [←residue ph x,atA]
  have ta:=t.1 (x - 1); have sa:=s.1 (x - 1); simp only [sub_add_cancel] at ta sa
  have tb:=t.1 x; have sb:=s.1 x
  constructor
  · by_contra ne; have flat : A (x - 1) = A x := by omega
    have pp : 0 < d (x - 1) := by dsimp only [d] at *; omega
    have hh:=(high _ pp).trans_eq hx.symm; dsimp only [h] at hh; rw [flat] at hh; nlinarith [pop.1]
  · by_contra ne; have up : A (x + 1) = A x + 1 := by omega
    have pp : 0 < d (x + 1) := by dsimp only [d] at *; omega
    have hh:=(high _ pp).trans_eq hx.symm; dsimp only [h] at hh; rw [up] at hh; nlinarith [pop.2]

private theorem down {n k : ℕ} (pop : 0 < k ∧ k < n) (A B : ℤ → ℤ)
    (t : tape n k A) (s : tape n k B)
    (order : ∀ i, B i ≤ A i) : ∃ w : List (Fin n), Down n A w B ∧ ∀ i : Fin n,
      (w.count i:ℤ) = A i.val - B i.val := by
  classical
  let bill:=fun X : ℤ → ℤ => ∑ i : Fin n, (X i.val - B i.val).toNat
  generalize he : bill A = e
  induction e using Nat.strong_induction_on generalizing A with
  | ind e ih =>
    by_cases eq : A = B
    · subst A; exact ⟨[],.nil _,by simp⟩
    have more : ∃ i, B i < A i := by
      by_contra! no; exact eq (funext (fun i => le_antisymm (no _) (order _)))
    obtain ⟨a,above,ready⟩:=corner pop A B t s more
    let C:=fun i : ℤ => if i % n = a.val then A i - 1 else A i
    have hn : (1:ℤ) < n := by omega
    have notBoth (i : ℤ) : ¬(i % n = a.val ∧ (i + 1) % n = a.val) := by
      rintro ⟨u,v⟩; have z:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (v.trans u.symm)
      rw [show i + 1 - i = 1 by omega,Int.emod_eq_of_lt (by omega) hn] at z; omega
    have cc : tape n k C := by
      constructor
      · intro i; dsimp only [C]; split_ifs with l r r
        · exact False.elim (notBoth i ⟨l,r⟩)
        · have b:=(ready i l).2; omega
        · have b:=(ready (i + 1) r).1; rw [add_sub_cancel_right] at b; omega
        · exact t.1 i
      · intro i; dsimp only [C]; rw [Int.add_emod_right,t.2]; split_ifs <;> omega
    have ordC i : B i ≤ C i := by
      dsimp only [C]; split_ifs with selected
      · have pp : Periodic (fun j => A j - B j) (n : ℤ) := by
          intro j; dsimp only; rw [t.2,s.2]; ring
        have z:=residue pp i; rw [selected] at z; omega
      · exact order i
    have loc (i : Fin n) : C i.val = if i = a then A i.val - 1 else A i.val := by
      dsimp only [C]; rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)]
      by_cases same : i = a <;> simp_all [Fin.ext_iff]
    have dec : bill C < e := by
      rw [←he]; dsimp only [bill]
      rw [←sum_erase_add _ _ (mem_univ a),
        ←sum_erase_add _ (fun i : Fin n => (A i.val - B i.val).toNat) (mem_univ a)]
      have other : ∀ x ∈ (univ : Finset (Fin n)).erase a,
          (C x.val - B x.val).toNat = (A x.val - B x.val).toNat := by
        intro x hx; rw [loc,ite_eq_right (mem_erase.mp hx).1]
      rw [sum_congr rfl other,loc,ite_eq_left rfl]; omega
    obtain ⟨w,ok,tally⟩:=ih _ dec C cc ordC rfl
    refine ⟨a::w,.slide a ready ok,?_⟩; intro i
    have val:=tally i; rw [loc] at val; by_cases eq : a = i
    · subst i; simp at val ⊢; omega
    · simp only [ite_eq_right (Ne.symm eq)] at val; simpa [List.count_cons,eq] using val

/-- **A prescribed signed current on an exclusion ring can be executed without counterflow.**
A circular binary word of $n$ sites has strictly between zero and $n$ occupied sites; the
starting rank height advances by the population per lap. Prescribe a periodic integer current
at each boundary, positive clockwise. Subtracting this current from the initial height must
produce zero-or-one occupancy increments, so its increments specify the required terminal
word. There is a clockwise token–hole script followed by a reversed clockwise script, with
exactly the positive and the negative parts of the prescribed current at every boundary.
No boundary is used in both directions. The attained height includes the specified absolute
seam current, hence also the named cyclic order when tokens are indexed by their initial rank.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered positions. The physical no-counterflow realization is local. Proved here. -/
theorem realize (n k : ℕ) (pop : 0 < k ∧ k < n) (A f : ℤ → ℤ) (t : tape n k A)
    (period : Periodic f (n : ℤ))
    (fits : ∀ i, let B := fun x => A x - f x; B i ≤ B (i + 1) ∧ B (i + 1) ≤ B i + 1) :
    let B := fun x => A x - f x
    ∃ Z, ∃ w v : List (Fin n), Down n A w Z ∧ Down n B v Z ∧
      ∀ i : Fin n, w.count i = (f i.val).toNat ∧ v.count i = (-f i.val).toNat := by
  intro B
  have s : tape n k B := ⟨fits,fun i => by dsimp only [B]; rw [t.2,period i]; ring⟩
  let Z:=fun x => min (A x) (B x)
  have zz : tape n k Z := by
    refine ⟨fun i => ?_,fun i => ?_⟩
    · obtain ⟨u,v⟩:=t.1 i; obtain ⟨j,l⟩:=s.1 i; dsimp only [Z]; omega
    · dsimp only [Z]; rw [t.2,s.2,min_add_add_right]
  obtain ⟨w,cw,p⟩:=down pop A Z t zz (fun _ => min_le_left ..)
  obtain ⟨v,ccw,q⟩:=down pop B Z s zz (fun _ => min_le_right ..)
  refine ⟨Z,w,v,cw,ccw,fun i => ?_⟩; have a:=p i; have b:=q i; dsimp only [Z,B] at a b; omega


/-- **The mark at a lifted site carries its clockwise rank modulo the token population.**
A flat step in the height word is a hole and carries no label. Otherwise the next register
value gives the token's name modulo the supplied population. For a genuine positive-population
tape, these names repeat after one lap and identify the tokens relative to the initial seam.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed word sites. The seam-relative names are local. Defined here. -/
def label (k : ℕ) (C : ℤ → ℤ) (i : ℤ) : Option ℤ :=
  if C (i+1)=C i then none else some (C (i+1)%k)

/-- **Whole-lap current offsets name the same target precisely modulo the number of tokens.**
The initial and target rank registers describe circular binary words with the same positive
population strictly smaller than the common ring length. Prescribe any integer extra net flow
$h$ around the ring. Subtracting it from the target register preserves the target support and
both configurations have a forward script to the same intermediate word. The two scripts use
exactly the positive and negative parts of the specified boundary currents. Two such offsets
give identical target token labels at all sites exactly when their difference is a multiple
of the population. The labels refer to cyclic rank, without renaming any token.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word positions. The named winding classes are local. Proved here. -/
theorem winding (n k : ℕ) (pop : 0 < k ∧ k < n) (A C : ℤ → ℤ) (a : tape n k A) (c : tape n k C) :
    (∀ h : ℤ, ∃ Z w v, Down n A w Z ∧ Down n (fun i => C i-h) v Z ∧
      ∀ i : Fin n, (w.count i:ℤ)-(v.count i:ℤ)=A i.val-C i.val+h) ∧
    ∀ h j : ℤ, (∀ i, label k (fun x => C x-h) i=label k (fun x => C x-j) i) ↔ (k:ℤ) ∣ j-h := by
  constructor
  · intro h; let f:=fun i => A i-C i+h
    have per : Periodic f (n:ℤ) := by intro i; dsimp only [f]; rw [a.2,c.2]; ring
    have endAt i : A i-f i=C i-h := by dsimp [f]; ring
    obtain ⟨Z,w,v,u,t,num⟩:=realize n k pop A f a per (fun i => by
      dsimp only; rw [endAt,endAt]; have z:=c.1 i; omega)
    refine ⟨Z,w,v,u,by simpa only [endAt] using t,fun i => ?_⟩
    obtain ⟨pos,neg⟩:=num i; rw [pos,neg]; dsimp [f]; omega
  · intro h j
    have marked : ∃ i : ℤ, C (i+1)≠C i := by
      by_contra! flat
      have keep (m : ℕ) : C m=C 0 := by
        induction m with | zero => rfl | succ m ih => exact (flat m).trans ih
      have lap:=c.2 0; simp only [zero_add,keep n] at lap; omega
    obtain ⟨i,hit⟩:=marked
    constructor
    · intro eq; have z:=eq i; simp only [label,sub_left_inj,hit,↓reduceIte,Option.some.injEq] at z
      have q:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mp z
      rw [show C (i+1)-h-(C (i+1)-j)=j-h by ring] at q; exact Int.dvd_of_emod_eq_zero q
    · intro dv x; by_cases bit : C (x+1)=C x; · simp [label,bit]
      have q : (C (x+1)-h)%(k:ℤ)=(C (x+1)-j)%k := by
        apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        rw [show C (x+1)-h-(C (x+1)-j)=j-h by ring]; exact Int.emod_eq_zero_of_dvd dv
      simp [label,bit,q]

end RingSlides

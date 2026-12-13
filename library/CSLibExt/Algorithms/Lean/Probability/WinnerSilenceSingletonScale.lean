/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Removing an unknown denominator by counting exactly one nomination -/

@[expose] public section
namespace SingletonScale
open Finset

/-- **The singleton fraction among nonempty runs is the total odds divided by the nonempty odds.**
Each of finitely many labels activates independently with strictly positive finite odds.
In this conditional reading it does not matter which of the active labels wins. The
one-activation events are pooled without their names; silent runs are discarded.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies independent random
trials. The censored singleton instrument is local. Defined here. -/
noncomputable def fraction {I : Type*} [Fintype I] (x : I → ℝ) := (∑ i,x i)/((∏ i,(1+x i))-1)

private theorem room {I : Type*} (U : Finset I) (x : I → ℝ) (pos : ∀ i ∈ U, 0 < x i) :
    (1≤∏ i ∈ U,(1+x i)) ∧ (U.Nonempty → 1 < (∏ i ∈ U,(1+x i))) ∧
    (U.Nonempty → (∏ i ∈ U,(1+x i))-1 < (∑ i ∈ U,x i)*(∏ i ∈ U,(1+x i))) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U off ih =>
    obtain ⟨one,strict,gap⟩:=ih (fun j jm => pos j (mem_insert_of_mem jm))
    have p:=pos i (mem_insert_self ..)
    rw [prod_insert off,sum_insert off]
    have s:=sum_nonneg (s:=U) (f:=x) (fun j jm => (pos j (mem_insert_of_mem jm)).le)
    have d : (∏ j ∈ U,(1+x j))-1 ≤ (∑ j ∈ U,x j)*(∏ j ∈ U,(1+x j)) := by
      by_cases has : U.Nonempty; · exact (gap has).le
      rw [Finset.not_nonempty_iff_eq_empty.mp has]; simp
    have a:=mul_pos p (lt_of_lt_of_le zero_lt_one one)
    refine ⟨by nlinarith,fun _ => by nlinarith,fun _ => ?_⟩
    nlinarith [mul_nonneg s a.le,mul_pos p a]

/-- **Conditional singleton frequency decreases strictly when any interior activation odds rise.**
There are at least two labels on a finite roster. In both profiles every label has
strictly positive finite odds. Increasing the odds of one or more labels without
lowering any other one strictly lowers the chance of exactly one active site among
nonempty runs. Conversely ordered profiles with equal readings coincide at every
label. No identity of a singleton, winning label, or silent run is needed for this test.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text supplies independent
bits. The strict censored comparison is local. Proved here. -/
theorem decrease {I : Type*} [Fintype I] [Nontrivial I] (x y : I → ℝ)
    (positive : ∀ i, 0 < x i) (larger : ∀ i, x i ≤ y i) :
    fraction y ≤ fraction x ∧ (fraction y = fraction x ↔ y = x) := by
  classical
  have localStep (a b : I → ℝ) (i : I) (pos : ∀ j, 0 < a j) (change : a i < b i)
      (keep : ∀ j,j ≠ i → a j = b j) : fraction b < fraction a := by
    let U:=univ.erase i; have non : U.Nonempty := by
      obtain ⟨j,ne⟩:=exists_ne i; exact ⟨j,mem_erase.mpr ⟨ne,mem_univ _⟩⟩
    let A:=∑ j ∈ U,a j; let V:=∏ j ∈ U,(1+a j)
    obtain ⟨one,strict,h⟩:=room U a (fun j _ => pos j); have gap:=h non
    change V-1 < A*V at gap; have vp : 1 < V := strict non
    have tail : (∑ j ∈ U,b j) = A := sum_congr rfl (fun j jm => (keep j (mem_erase.mp jm).1).symm)
    have prod : (∏ j ∈ U,(1+b j)) = V :=
      prod_congr rfl (fun j jm => by rw [keep j (mem_erase.mp jm).1])
    have calcAt (z : I → ℝ) : fraction z = ((∑ j ∈ U,z j)+z i)/((∏ j ∈ U,(1+z j))*(1+z i)-1) := by
      dsimp only [fraction,U]
      rw [sum_erase_add univ z (mem_univ i),prod_erase_mul univ _ (mem_univ i)]
    rw [calcAt b,calcAt a,tail,prod]; change (A+b i)/(V*(1+b i)-1) < (A+a i)/(V*(1+a i)-1)
    have l:=pos i; have pp:=mul_pos (lt_trans zero_lt_one vp) l
    have pq:=mul_pos (lt_trans zero_lt_one vp) (l.trans change)
    apply (div_lt_div_iff₀ (by nlinarith) (by nlinarith)).mpr
    nlinarith [mul_pos (sub_pos.mpr change) (sub_pos.mpr gap)]
  let mixed:=fun (S : Finset I) i => if i ∈ S then y i else x i
  have compare (S : Finset I) : fraction (mixed S) ≤ fraction x ∧
      (fraction (mixed S) = fraction x → ∀ i ∈ S,x i = y i) := by
    induction S using Finset.induction_on with
    | empty => simp [mixed]
    | @insert i S off ih =>
      have keep j (ne : j ≠ i) : mixed S j = mixed (insert i S) j := by simp [mixed,ne]
      by_cases eq : x i = y i
      · have same : mixed (insert i S) = mixed S := by
          funext j; by_cases h : j = i <;> simp [mixed,h,eq,off]
        rw [same]; exact ⟨ih.1,fun h j jm => (mem_insert.mp jm).elim (fun e => e ▸ eq) (ih.2 h j)⟩
      · have l : mixed S i < mixed (insert i S) i := by
          simpa [mixed,off] using lt_of_le_of_ne (larger i) eq
        have strict:=localStep _ _ i (fun j => by dsimp [mixed]; split_ifs <;> grind) l keep
        exact ⟨strict.le.trans ih.1,fun h => False.elim ((strict.trans_le ih.1).ne h)⟩
  have z:=compare univ; have eq : mixed univ = y := by funext i; simp [mixed]
  rw [eq] at z; exact ⟨z.1,⟨fun h => funext fun i => (z.2 h i (mem_univ _)).symm,fun h => h ▸ rfl⟩⟩

/-- **Expose a finite list of independent nominees before applying a winner rule.**
From a given current set, each listed label is inserted with its individual
probability; the report is the expected real score on the final set. The order
is bookkeeping only when the list contains each candidate once.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text supplies randomized
choices. The active-set observation is local. Defined here. -/
noncomputable def draw {I : Type*} [DecidableEq I] (p : I → ℝ) :
    List I → (Finset I → ℝ) → Finset I → ℝ
  | [],f,S => f S
  | j::l,f,S => (1-p j)*draw p l f S+p j*draw p l f (insert j S)

private theorem addPay {I : Type*} [DecidableEq I] (p : I → ℝ) (l : List I) (S T : Finset I)
    (w : I → Finset I → ℝ) : (∑ i ∈ T,draw p l (w i) S) = draw p l (fun A => ∑ i ∈ T,w i A) S := by
  induction l generalizing S with
  | nil => rfl
  | cons j l ih => simp only [draw,sum_add_distrib,←mul_sum,ih]

private theorem growing {I : Type*} [DecidableEq I] (T : Finset I) (w : Finset I → ℝ)
    (up : ∀ j S, j ∈ T → w S ≤ w (insert j S)) (down : ∀ j S, j ∉ T → w (insert j S) ≤ w S)
    (p q : I → ℝ) (phys : ∀ j, 0 < p j ∧ p j < 1 ∧ 0 < q j ∧ q j < 1)
    (inside : ∀ j ∈ T, p j ≤ q j) (out : ∀ j ∉ T, q j ≤ p j)
    (l : List I) (S : Finset I) : draw p l w S ≤ draw q l w S := by
  have slope j (l : List I) (S : Finset I) : (j ∈ T → draw p l w S ≤ draw p l w (insert j S)) ∧
      (j ∉ T → draw p l w (insert j S) ≤ draw p l w S) := by
    induction l generalizing S with
    | nil => exact ⟨up j S,down j S⟩
    | cons a l ih =>
      have aa:=ih S; have bb:=ih (insert a S); rw [Finset.insert_comm j a] at bb
      dsimp only [draw]; have x:=(sub_pos.mpr (phys a).2.1).le; have y:=(phys a).1.le
      exact ⟨fun m => add_le_add (mul_le_mul_of_nonneg_left (aa.1 m) x)
               (mul_le_mul_of_nonneg_left (bb.1 m) y),
        fun m => add_le_add (mul_le_mul_of_nonneg_left (aa.2 m) x)
               (mul_le_mul_of_nonneg_left (bb.2 m) y)⟩
  induction l generalizing S with
  | nil => rfl
  | cons j l ih =>
    have a:=ih S; have b:=ih (insert j S); have sl:=slope j l S
    have upper:=add_le_add (mul_le_mul_of_nonneg_left a (sub_pos.mpr (phys j).2.2.2).le)
      (mul_le_mul_of_nonneg_left b (phys j).2.2.1.le)
    dsimp only [draw]; apply le_trans _ upper; by_cases m : j ∈ T
    · nlinarith [mul_nonneg (sub_nonneg.mpr (inside j m)) (sub_nonneg.mpr (sl.1 m))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (out j m)) (sub_nonneg.mpr (sl.2 m))]

private theorem slope {I : Type*} [DecidableEq I] (p : I → ℝ) (phys : ∀ j, 0 < p j ∧ p j < 1)
    (w : Finset I → ℝ) (j : I) (up : ∀ S, w S ≤ w (insert j S)) (strict : w ∅ < w {j})
    (l : List I) :
    (∀ S,draw p l w S ≤ draw p l w (insert j S)) ∧ draw p l w ∅<draw p l w {j} := by
  induction l with
  | nil => exact ⟨up,strict⟩
  | cons k l ih =>
    have a:=(phys k).1; have b:=sub_pos.mpr (phys k).2
    constructor
    · intro S; have h:=ih.1 (insert k S); rw [Finset.insert_comm j k] at h
      exact add_le_add (mul_le_mul_of_nonneg_left (ih.1 S) b.le) (mul_le_mul_of_nonneg_left h a.le)
    · have h:=ih.1 {k}; rw [Finset.pair_comm j k] at h
      dsimp only [draw]
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ih.2 b)
        (mul_le_mul_of_nonneg_left h a.le)

private theorem strictGrow {I : Type*} [DecidableEq I] (T : Finset I) (w : Finset I → ℝ)
    (up : ∀ j S, j ∈ T → w S ≤ w (insert j S)) (down : ∀ j S, j ∉ T → w (insert j S) ≤ w S)
    (p q : I → ℝ) (phys : ∀ j, 0 < p j ∧ p j < 1 ∧ 0 < q j ∧ q j < 1)
    (inside : ∀ j ∈ T, p j ≤ q j) (out : ∀ j ∉ T, q j ≤ p j) (j : I) (increase : p j < q j)
    (member : j ∈ T) (hit : w ∅ < w {j}) (l : List I) (present : j ∈ l) :
    draw p l w ∅<draw q l w ∅ := by
  induction l with
  | nil => simp at present
  | cons i l ih =>
    have bound:=growing T w up down p q phys inside out l {i}
    have zero:=growing T w up down p q phys inside out l ∅
    have a:=(phys i).2.2.1; have b:=sub_pos.mpr (phys i).2.2.2
    have weak (l : List I) (f : Finset I → ℝ) (mon : ∀ S,f S ≤ f (insert i S)) (S : Finset I) :
        draw p l f S ≤ draw p l f (insert i S) := by
      induction l generalizing S with
      | nil => exact mon S
      | cons k l step =>
        have h:=step (insert k S); rw [Finset.insert_comm i k] at h
        exact add_le_add (mul_le_mul_of_nonneg_left (step S) (sub_pos.mpr (phys k).2.1).le)
          (mul_le_mul_of_nonneg_left h (phys k).1.le)
    have swap : (1-p i)*draw p l w ∅+p i*draw p l w {i} ≤
        (1-q i)*draw p l w ∅+q i*draw p l w {i} := by
      by_cases m : i ∈ T
      · have h : draw p l w ∅ ≤ draw p l w {i} := weak l w (fun S => up i S m) ∅
        nlinarith [mul_nonneg (sub_nonneg.mpr (inside i m)) (sub_nonneg.mpr h)]
      · have rev (l : List I) (S : Finset I) : draw p l w (insert i S) ≤ draw p l w S := by
          induction l generalizing S with
          | nil => exact down i S m
          | cons k l step =>
            have h:=step (insert k S); rw [Finset.insert_comm i k] at h
            exact add_le_add (mul_le_mul_of_nonneg_left (step S) (sub_pos.mpr (phys k).2.1).le)
              (mul_le_mul_of_nonneg_left h (phys k).1.le)
        have h : draw p l w {i} ≤ draw p l w ∅ := rev l ∅
        nlinarith [mul_nonneg (sub_nonneg.mpr (out i m)) (sub_nonneg.mpr h)]
    dsimp only [draw]
    rcases List.mem_cons.mp present with eq|rest
    · subst i
      have h:=(slope p (fun i => ⟨(phys i).1,(phys i).2.1⟩) w j (fun S => up j S member) hit l).2
      apply lt_of_lt_of_le _ (add_le_add (mul_le_mul_of_nonneg_left zero b.le)
        (mul_le_mul_of_nonneg_left bound a.le))
      change (1-p j)*draw p l w ∅+p j*draw p l w {j} < (1-q j)*draw p l w ∅+q j*draw p l w {j}
      nlinarith [mul_pos (sub_pos.mpr increase) (sub_pos.mpr h)]
    · exact lt_of_le_of_lt swap (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (ih rest) b)
        (mul_le_mul_of_nonneg_left bound a.le))

/-- **The conditional winner shares and one unnamed singleton rate determine all nomination odds.**
A finite roster has at least two labels, includes every label, and lists it once.
Nominations are independent with strictly positive finite real odds in both models.
Use the same choice rule in each: it gives nonnegative shares to active labels only,
sums to one on a nonempty active set and cannot raise a surviving label's share by
adding competitors. Silent runs are unreported, so the two *absolute* winner tables
may differ by an arbitrary positive scale. If their conditional shares agree and
their probabilities of exactly one nomination given nonempty activity agree, the
two odds profiles coincide. The singleton's identity is never inspected.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies random choices. The
silence-free calibration is local. Proved here. -/
theorem identify {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I] (l : List I)
    (roster : l.Perm (univ : Finset I).toList) (w : I → Finset I → ℝ) (nn : ∀ i S, 0 ≤ w i S)
    (dead : ∀ i S, i ∉ S → w i S = 0) (one : ∀ S : Finset I,S.Nonempty → (∑ i,w i S) = 1)
    (reg : ∀ i S U, i ∈ S → S⊆U → w i U ≤ w i S) (x y : I → ℝ)
    (pos : ∀ i, 0 < x i ∧ 0 < y i) (scale : {a : ℝ // 0 < a}) :
    let a:ℝ:=scale
    let p:=fun i => x i/(1+x i)
    let q:=fun i => y i/(1+y i)
    (∀ i,draw q l (w i) ∅=a*draw p l (w i) ∅) → fraction x = fraction y → x = y := by
  intro a p q obs single
  have all (i : I) : i ∈ l := roster.mem_iff.mpr (by simp)
  have phys i : 0 < p i ∧ p i < 1 ∧ 0 < q i ∧ q i < 1 := by
    have ⟨px,py⟩:=pos i; dsimp [p,q]
    refine ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith),
                                  by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  have cmp i : p i < q i ↔ x i < y i := by
    have ⟨px,py⟩:=pos i; dsimp [p,q]; rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    constructor <;> intro h <;> nlinarith
  have compare (p q : I → ℝ) (phys : ∀ i,0 < p i ∧ p i < 1 ∧ 0 < q i ∧ q i < 1)
      (below : ∀ i,draw q l (w i) ∅≤draw p l (w i) ∅) : ∀ i,q i ≤ p i := by
    intro j; by_contra! inc
    let T:=univ.filter (fun i => p i < q i); let F:=fun S : Finset I => ∑ i ∈ T,w i S
    have zero : F ∅=0 := by simp [F,dead]
    have good (i : I) (U : Finset I) (miss : i ∉ U) (S : Finset I) :
        (∑ u ∈ U,w u (insert i S))≤∑ u ∈ U,w u S := by
      apply sum_le_sum; intro u um; by_cases m : u ∈ S
      · exact reg u S _ m (subset_insert ..)
      · have no : u ∉ insert i S := by simp [show u ≠ i by grind,m]
        rw [dead _ _ no]; exact nn ..
    have partition S (non : S.Nonempty) : F S+(∑ i ∈ univ \ T,w i S) = 1 := by
      rw [←one S non]; exact sum_add_sum_compl T _
    have member : j ∈ T := by simp [T,inc]
    have hit : F {j}=1 := by
      rw [←one {j} (singleton_nonempty j)]; apply sum_subset (subset_univ T)
      intro i _ im; apply dead; simp only [mem_singleton]; grind
    have growth i S (m : i ∈ T) : F S ≤ F (insert i S) := by
      by_cases e : S=∅; · subst S; rw [zero]; exact sum_nonneg (fun _ _ => nn ..)
      have h:=good i (univ \ T) (by simp [m]) S
      linarith [partition S (nonempty_iff_ne_empty.mpr e),
        partition (insert i S) (insert_nonempty ..)]
    have dec:=strictGrow T F growth (fun i S m => good i T m S) p q phys
      (fun i m => (mem_filter.mp m).2.le)
      (fun i m => le_of_not_gt (fun h => m (mem_filter.mpr ⟨mem_univ _,h⟩)))
      j inc member (by linarith [zero,hit]) l (all j)
    have bound:=sum_le_sum (s:=T) (fun i _ => below i); rw [addPay,addPay] at bound
    exact dec.not_ge bound
  have positive (p : I → ℝ) (phys : ∀ i,0 ≤ p i ∧ p i ≤ 1) (S : Finset I) (i : I) (l : List I) :
      0 ≤ draw p l (w i) S := by
    induction l generalizing S with
    | nil => exact nn ..
    | cons j l ih => exact add_nonneg (mul_nonneg (sub_nonneg.mpr (phys j).2) (ih S))
                        (mul_nonneg (phys j).1 (ih _))
  by_cases lo : a ≤ 1
  · have h:=compare p q phys (fun i => by rw [obs]; exact mul_le_of_le_one_left (positive p
          (fun j => ⟨(phys j).1.le,(phys j).2.1.le⟩) ∅ i l) lo)
    have rev i : y i ≤ x i := le_of_not_gt (fun z => (h i).not_gt ((cmp i).mpr z))
    exact (decrease y x (fun i => (pos i).2) rev).2.mp single
  · have maj i : draw p l (w i) ∅≤draw q l (w i) ∅ := by
      rw [obs]; apply le_mul_of_one_le_left
      · exact positive p (fun j => ⟨(phys j).1.le,(phys j).2.1.le⟩) ∅ i l
      · linarith
    have h:=compare q p (fun i => ⟨(phys i).2.2.1,(phys i).2.2.2,(phys i).1,(phys i).2.1⟩) maj
    have le i : x i≤y i := by
      by_contra! lt; have a:=h i; have ⟨px,py⟩:=pos i
      change x i/(1+x i)≤y i/(1+y i) at a
      have z:=(div_le_div_iff₀ (by linarith : 0<1+x i) (by linarith : 0<1+y i)).mp a
      nlinarith
    exact ((decrease x y (fun i => (pos i).1) le).2.mp single.symm).symm

end SingletonScale
